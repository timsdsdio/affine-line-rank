"""Direct binary incidence rank on CUDA. No rank formula or special basis is used."""
import argparse
import ctypes as ct
import os
from pathlib import Path
from time import perf_counter

import torch

HERE = Path(__file__).resolve().parent
P = ct.c_void_p
I = ct.c_int


def check(status):
    if status:
        raise RuntimeError(f"CUDA or NVRTC status {status}")


def compile_cuda():
    if os.name == "nt":
        lib = Path(torch.__file__).parent / "lib"
        nvrtc = ct.WinDLL(str(lib / "nvrtc64_120_0.dll"))
        driver = ct.WinDLL("nvcuda.dll")
    else:
        nvrtc = ct.CDLL("libnvrtc.so.12")
        driver = ct.CDLL("libcuda.so.1")
    source = (HERE / "panels.cu").read_bytes()
    prog = P()
    check(nvrtc.nvrtcCreateProgram(ct.byref(prog), source, b"panels.cu", 0, None, None))
    major, minor = torch.cuda.get_device_capability()
    args = (ct.c_char_p * 2)(b"--std=c++14", f"--gpu-architecture=compute_{major}{minor}".encode())
    rc = nvrtc.nvrtcCompileProgram(prog, len(args), args)
    size = ct.c_size_t()
    if rc:
        check(nvrtc.nvrtcGetProgramLogSize(prog, ct.byref(size)))
        log = ct.create_string_buffer(size.value)
        check(nvrtc.nvrtcGetProgramLog(prog, log))
        raise RuntimeError(log.value.decode())
    check(nvrtc.nvrtcGetPTXSize(prog, ct.byref(size)))
    ptx = ct.create_string_buffer(size.value)
    check(nvrtc.nvrtcGetPTX(prog, ptx))
    check(nvrtc.nvrtcDestroyProgram(ct.byref(prog)))
    mod = P()
    check(driver.cuModuleLoadData(ct.byref(mod), ptx))
    kernels = {}
    for name in ("build", "audit", "pick", "gather", "update"):
        fn = P()
        check(driver.cuModuleGetFunction(ct.byref(fn), mod, name.encode()))
        kernels[name] = fn
    stream = P(torch.cuda.current_stream().cuda_stream)

    def launch(name, gx, gy, *values):
        args = (P * len(values))(*(ct.addressof(x) for x in values))
        check(driver.cuLaunchKernel(kernels[name], gx, gy, 1, 256, 1, 1, 0,
                                    stream, args, None))

    return launch


def direct(q, launch):
    if not (8 <= q <= 512 and q & (q - 1) == 0):
        raise ValueError("q must be a power of two from 8 through 512")
    n, words = q*q*3//2, q*q//32
    torch.cuda.empty_cache()
    if torch.cuda.mem_get_info()[0] < 4*n*words + (1 << 30):
        raise RuntimeError("Insufficient free VRAM to run with 1 GiB of headroom")

    def zeros(*shape, dtype=torch.int32):
        return torch.zeros(shape, dtype=dtype, device="cuda")

    start = perf_counter()
    matrix, saved = zeros(words, n), zeros(words, 32)
    weights, ids = zeros(n), zeros(32)
    ranks, bad, slots = zeros(words), zeros(1), zeros(32, dtype=torch.int64)
    A, S, W = P(matrix.data_ptr()), P(saved.data_ptr()), P(weights.data_ptr())
    B, D, H = P(bad.data_ptr()), P(ids.data_ptr()), P(slots.data_ptr())
    launch("build", n, 1, A, I(q), I(n))
    launch("audit", n, 1, A, I(q), I(n), B)
    if bad.item():
        raise RuntimeError("Initial incidence matrix check failed")
    print(f"q={q} verified {n} rows and {n*q} ones", flush=True)
    for w in range(words):
        slots.zero_()
        head, score = P(A.value + 4*n*w), P(ranks.data_ptr()+4*w)
        rem = words-w
        launch("pick", (n+255)//256, 1, head, I(n), H, D, W, score)
        launch("gather", (rem+7)//8, 1, head, I(n), I(rem), H, D, S)
        launch("update", rem, min(16, (n+255)//256), head, I(n), W, S, score, B)
        if (w+1) % 64 == 0 or w+1 == words:
            if bad.item():
                raise RuntimeError(f"Residual found by panel {w}")
            if q >= 256 and (w+1) % 256 == 0:
                print(f"  panels {w+1}/{words} rank {ranks.sum().item()} "
                      f"elapsed {perf_counter()-start:.1f}s", flush=True)
    ans = ranks.sum().item()
    # Check that every column was cleared, including all selected pivot rows.
    for block in matrix.split(128):
        if torch.count_nonzero(block).item():
            raise RuntimeError("Trailing matrix is nonzero")
    print(f"RESULT q={q} rows={n} columns={q*q} rank={ans} "
          f"seconds={perf_counter()-start:.3f} residual=0", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", nargs="+", type=int, help="powers of two, e.g. 8 16 32 64")
    sizes = parser.parse_args().q
    torch.cuda.init()
    torch.empty(1, device="cuda")
    print(torch.cuda.get_device_name(), "PyTorch", torch.__version__,
          "CUDA", torch.version.cuda, flush=True)
    run = compile_cuda()
    for size in sizes:
        direct(size, run)
