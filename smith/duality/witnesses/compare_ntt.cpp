// Independent schoolbook checks of the finite Fourier shortcut in fast.cpp.
#define main cyclic_checker_main
#include "fast.cpp"
#undef main
#include <random>

int main() {
    for (int h=0; h<q; ++h)
        for (int j=0; j<q; ++j)
            indices[h][j]=h*j%q;
    std::mt19937 source(15019);
    Batch total{}; Vec direct{};
    for(int step=0;step<q;++step) {
        Vec a{}, b{};
        for(int j=0;j<q;++j){
            a[j]=source()%M;
            b[j]=source()%M;
        }
        Pair g,t;
        transform(g,a);
        transform(t,b);
        add(total,t,g,step);
        combine(direct,b,a,step);
        check(recover(total)==direct,"finite Fourier mismatch");
    }
    for (int sign : {-1,1}) {
        Vec a{}, b{};
        a.fill(M/2); b.fill(sign>0 ? M/2 : M/2+1);
        Pair g,t; transform(g,a); transform(t,b);
        Batch extremes{};
        for(int j=0;j<D;++j) add(extremes,t,g,j%q);
        Vec high = recover(extremes);
        for(auto coeff : high)
            check(coeff==(LL(D)*q*a[0]*b[0])%M,"signed remaindering limit");
    }
    std::cout << "Checked all " << q << " substitutions and both signed extremes.\n";
}
