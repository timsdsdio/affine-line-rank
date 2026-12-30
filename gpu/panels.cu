// GF(2) elimination on the complete line-by-point matrix.
// Each uint32 packs 32 adjacent columns. Consecutive rows are adjacent in memory.
typedef unsigned int U;
typedef unsigned long long Wide;

extern "C" __global__ void build(U *A, int q, int n) {
    int r = blockIdx.x;
    int m = r/q, z = r%q;
    for (int j=threadIdx.x; j<q; j+=blockDim.x) {
        int x, y;
        if (m<q) { y=j; x=(z-m*y)&(q-1); }
        else { x=j; y=(z-2*(m-q)*x)&(q-1); }
        int col = x*q+y;
        atomicOr(A+(Wide)(col/32)*n+r, 1u<<(col%32));
    }
}

// Verify every initial nonzero directly against ax+by=z, and the support size.
extern "C" __global__ void audit(const U *A, int q, int n, int *bad) {
    int r = blockIdx.x, m = r/q, z = r%q;
    int a = m<q ? 1 : 2*(m-q), b = m<q ? m : 1;
    int count = 0;
    for (int w=threadIdx.x; w<q*q/32; w+=blockDim.x) {
        U v = A[(Wide)w*n+r];
        count += __popc(v);
        while(v) {
            int col = 32*w+__ffs(v)-1;
            if (((a*(col/q)+b*(col%q))&(q-1))!=z) atomicExch(bad,1);
            v &= v-1;
        }
    }
    __shared__ int num;
    if (!threadIdx.x) num=0;
    __syncthreads();
    atomicAdd(&num,count);
    __syncthreads();
    if (!threadIdx.x && num!=q) atomicExch(bad,1);
}

// Slots are write-once. Publish the reduced panel and its expression in
// terms of the original selected rows in a single 64-bit atomic operation.
extern "C" __global__ void pick(const U *a, int n, Wide *slots, int *ids,
                                U *weights, int *ranks) {
    int i=blockDim.x*blockIdx.x+threadIdx.x;
    if(i>=n) return;
    U v=a[i], c=0;
    while(v) {
        int bit=__ffs(v)-1;
        U e=1u<<bit;
        Wide entry=(Wide(c^e)<<32)|v;
        Wide prev=atomicCAS(slots+bit,0ull,entry);
        if(!prev) {
            ids[bit]=i;
            atomicAdd(ranks,1);
            c=e;
            break;
        }
        v^=U(prev);
        c^=U(prev>>32);
    }
    weights[i]=c;
}

// Snapshot the selected rows before any block writes to the trailing matrix.
extern "C" __global__ void gather(const U *a, int n, int remaining, const Wide *slots,
                                  const int *ids, U *packed) {
    int i=blockIdx.x*blockDim.x+threadIdx.x, k=i%32;
    if(i<remaining*32)
        packed[i]=slots[k] ? a[(Wide)(i/32)*n+ids[k]] : 0u;
}

// Apply the same combination to the entire row, including the current panel.
// The current panel must reduce to zero, and is checked for every row.
extern "C" __global__ void update(U *a, int n, const U *weights, const U *packed,
                                  const int *rank, int *bad) {
    int w = blockIdx.x, j=threadIdx.x;
    if(!*rank && w) return;
    __shared__ U p[32], lut[4][256];
    if(j<32) p[j]=packed[w*32+j];
    __syncthreads();
    if(w && !__syncthreads_or(j<32 && p[j&31]!=0u)) return;
    #pragma unroll
    for(int k=0;k<4;k++) {
        U a0=0;
        #pragma unroll
        for(int b=0;b<8;b++) if((j>>b)&1) a0^=p[8*k+b];
        lut[k][j]=a0;
    }
    __syncthreads();
    for(int r=blockIdx.y*256+j; r<n; r+=gridDim.y*256) {
        U v=weights[r];
        if(v || !w) {
            Wide pos=(Wide)w*n+r;
            U out=a[pos]^lut[0][v&255]^lut[1][(v>>8)&255]
                        ^lut[2][(v>>16)&255]^lut[3][v>>24];
            a[pos]=out;
            if(!w && out!=0u) atomicExch(bad,2);
        }
    }
}
