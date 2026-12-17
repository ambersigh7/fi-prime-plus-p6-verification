/* SPDX-License-Identifier: Apache-2.0
   Verify retained peaks independently by integer trial division. */
#ifdef PORTABLE_HEADERS
#include <stdio.h>
#else
extern int printf(const char *, ...);
extern int scanf(const char *, ...);
#endif
typedef unsigned long long U;
static unsigned char composite[1000001];
static unsigned primes[80000], npr;
static int prime(U u){
    if(u<2 || u>1000000000000ULL) return 0;
    for(unsigned i=0;i<npr;++i){
        U d=primes[i];
        if(d*d>u) break;
        if(u%d==0) return 0;
    }
    return 1;
}
int main(void){
    for(unsigned i=2;i<=1000000;++i) if(!composite[i]){
        if(npr>=80000) return 1;
        primes[npr++]=i;
        if(i<=1000) for(unsigned j=i*i;j<=1000000;j+=i) composite[j]=1;
    }
    if(npr!=78498) return 2;
    U v[56],blocks=0;
    while(scanf("%llu",&v[0])==1){
        for(int i=1;i<56;++i) if(scanf("%llu",&v[i])!=1) return 3;
        for(int j=0;j<2;++j){
            U x=v[14+7*j],bound=v[13+7*j],prev=0;
            int start=j?38:23;
            if(x%2 || x<2*v[0] || x>=2*v[1]) return 4;
            for(int k=0;k<5+j;++k){
                int off=start+3*k;
                U p=v[off],l=v[off+1],m=v[off+2],r=x-p;
                if(p>=x/2 || l>1000000 || !m || m>1000000 || l*l+m*m!=p) return 5;
                if(p<=1000000 && p*p<=x/2) return 6;
                if(!prime(p)||!prime(l)||!prime(r)) return 7;
                if(r-p<=prev) return 8;
                prev=r-p;
                for(int t=start;t<off;t+=3)
                    if(l==v[t+1] || m==v[t+2]) return 9;
            }
            if(prev!=bound) return 10;
        }
        ++blocks;
    }
    printf("%llu\n",blocks);
    return blocks?0:11;
}
