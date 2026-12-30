/* Recreate the original affine incidence rows (q^2 sites each) and
   eliminate them directly over F2. C11, GCC or Clang. No external libraries.
   cc -O3 -march=native rank_binary.c -o rank_binary && ./rank_binary */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static int direct_rank(int q){
    int n=q*q, len=(n+63)/64;
    uint64_t **rows=calloc(n,sizeof *rows);
    uint64_t *r=calloc(len,sizeof *r);
    if (!r || !rows) abort();
    int rank=0;
    /* Normal A=1: points (z-m*t,t); normal B=1: (t,z-m*t), m even. */
    for(int j=0;j<q*3/2;j++){
        int m=(j/3)*2+(j%3==1);
        for(int z=0;z<q;z++){
            memset(r,0,len*sizeof *r);
            for(int t=0;t<q;t++){
                int a=(z+q*q-m*t)%q;
                int pt=j%3==2?t*q+a:a*q+t;
                r[pt/64] |= UINT64_C(1)<<(pt%64);
            }
            for(int w=0;w<len;w++){
                while(r[w]){
                    int b=w*64+__builtin_ctzll(r[w]);
                    if(!rows[b]){
                        rows[b]=malloc((len-w)*sizeof *r);
                        if(!rows[b]) abort();
                        memcpy(rows[b],r+w,(len-w)*sizeof *r);
                        rank++;
                        goto nextrow;
                    }
                    const uint64_t *restrict src=rows[b];
                    for(int i=w;i<len;i++)r[i]^=src[i-w];
                }
            }
            nextrow:;
        }
    }
    for(int i=0;i<n;i++)free(rows[i]);
    free(rows); free(r);
    return rank;
}
/* Floor-sum prediction specialized to p=2 and q=2^s. */
static int prediction(int q){
    int rank=0;
    for(int i=0;i<3*q/2;i++){
        int cost=i;
        for(int d=1;2*d<q;d*=2) cost+=d*(i/(3*d));
        if(cost<q) rank+=q-cost;
    }
    return rank;
}

int main(void){
    puts("q,rows,columns,observed,predicted");
    for(int q=2;q<=256;q*=2){
        int value=direct_rank(q), want=prediction(q);
        printf("%d,%d,%d,%d,%d\n",q,q*q*3/2,q*q,value,want);
        fflush(stdout);
        if(value!=want) return EXIT_FAILURE;
    }
    return EXIT_SUCCESS;
}
