# Direct binary rank on the GPU

This program builds the entire incidence matrix and performs elimination over the two-element field. It has no table of expected ranks, direction costs, preferred lines or stopping rule based on the theorem.

## Reproduction

The recorded run used Windows, Python 3.11, the CUDA 12.8 build of PyTorch 2.7.1, NVIDIA driver 610.88 and a GeForce RTX 4090. The program uses PyTorch for device buffers and loads the CUDA driver and NVRTC through ctypes. On Windows it expects the NVRTC DLL from this PyTorch build. The Linux loading path for CUDA 12 is untested and requires libnvrtc.so.12 on the loader path.

From this directory with a suitable CUDA-enabled PyTorch environment, run

```sh
python direct.py 8 16 32 64 128 256 512
```

Keep the GPU free for this run. The matrix alone occupies 768 MiB at 256 and 12 GiB at 512. The script checks for an additional 1 GiB of free memory. Omit the largest sizes if necessary. The next power of two would need 192 GiB for the matrix with this layout. The translation-orbit check in the adjacent directory covers 1024 on a CPU.

The [recorded output](rtx4090.txt) omits interim progress lines. Compare the ranks and residuals. Timing includes allocation, construction, checks and elimination after compilation. Occupancy, initialization costs and the choice of pivots can vary between runs.

## Checks and elimination

1. Generate all points on each line. Pack 32 adjacent point columns into each word. Verify that every row has exactly q set bits and each one satisfies its line equation. Each direction has a unit coordinate, so this accounts for the entire row.
2. For each successive 32-column panel, reduce row words by their lowest set bit. Each pivot slot starts empty and is written once by atomic compare-and-swap. The 64-bit entry publishes both a reduced word and a mask expressing it as a sum of the selected original rows in this panel. A successful insertion contributes a new independent row. Each unsuccessful collision cancels the lowest bit and strictly advances.
3. At the kernel boundary, every panel row has a mask expressing it in the chosen rows. A pivot's own mask is a singleton. Snapshot the selected rows before making any changes to the trailing columns.
4. Four lookup tables for eight bits each give the indicated XOR combination. Subtract it from every row including the selected rows. The selected rows are now zero, with their contribution already counted. The remaining rows vanish on this panel. Their span intersects the selected span trivially because the selected rows were independent on this panel. This justifies adding the panel rank to the rank of the residual.
5. Test every panel after its update and check the entire matrix for nonzero words at the end. The zero residual checks that all panels cleared. The mathematical justification for the count is pivot independence. CPU elimination and translation orbits supply additional comparisons.

The exact source digests from the measured run are

```text
ee935bb1100f8a04617ccd2959a9bc8b0f3e3910655d71aad0f037c190f42e90  direct.py
a710bb304020f19a22c8e50196a2ac11e54f1f9074718e0b33a6fb3cccfa22d1  panels.cu
```
