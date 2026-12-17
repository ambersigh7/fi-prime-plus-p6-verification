/* SPDX-License-Identifier: Apache-2.0
   Based on ../computation/near.c. Keep six rows and record the fourth
   hash to cross-check against ../four/independent.c. The other two
   hashes extend the same rule to the first five and six choices. */
#ifdef PORTABLE_HEADERS
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#else
extern int printf(const char *, ...);
extern int fflush(void *);
extern unsigned long long strtoull(const char *, char **, int);
extern double sqrt(double);
extern void *memset(void *, int, unsigned long long);
#endif

typedef unsigned long long U;
typedef unsigned int I;
typedef struct { I l,m; } Pair;
typedef struct { I index,l,m; } FI;
enum { BLOCK=4194304, PAD=1048576, LEN=BLOCK+2*PAD, ROOT=1000000 };
static unsigned char composite[LEN/2], small[ROOT+1];
static I primes[80000];
static Pair coords[LEN/2];
static FI list[LEN/2+1];

static I isqrt(U n) {
    U t=(U)sqrt((double)n);
    while(t*t>n) --t;
    while((t+1)*(t+1)<=n) ++t;
    return (I)t;
}
static I init(void) {
    I cnt=0;
    for(I i=2;i<=ROOT;i++) if(!small[i]){
        primes[cnt++]=i;
        if(i<=ROOT/i) for(I j=i*i;j<=ROOT;j+=i) small[j]=1;
    }
    return cnt;
}
static int block(U low,U high,I np) {
    U a=(low>PAD?low-PAD:0)&~1ULL;
    U z=(high+PAD+1)&~1ULL;
    if(z-a>LEN || z>(U)ROOT*ROOT || (a&1) || (z&1)) return 2;
    I size=(I)((z-a)/2);
    memset(composite,0,size);
    memset(coords,0,(U)size*sizeof(Pair));
    if(!a) composite[0]=1;
    for(I i=1;i<np;i++){
        U d=primes[i];
        if(d*d>=z) break;
        U start=((a+d-1)/d)*d;
        if(start<d*d) start=d*d;
        if(!(start&1)) start+=d;
        for(I j=(I)((start-a)/2);j<size;j+=(I)d) composite[j]=1;
    }
    for(I i=0;i<np;i++){
        U l=primes[i],ll=l*l;
        if(ll>=high) break;
        U m=ll<a ? isqrt(a-ll):1;
        if(ll+m*m<a) ++m;
        if((m^l)%2==0) ++m;
        for(;ll+m*m<high;m+=2){
            U p=ll+m*m;
            I j=(I)((p-a)/2);
            if(!composite[j]) coords[j]=(Pair){(I)l,(I)m};
        }
    }
    I len=0;
    for(I j=0;j<size;j++) if(coords[j].l)
        list[len++]=(FI){2*j+1,coords[j].l,coords[j].m};
    I cursor=0;
    U shortCount[3]={0},fail[3]={0},last[3]={0},wide[3]={0};
    U gap[3]={0},peak[3]={0},digest[3]={0};
    FI rec[3][6]={{{0}}};
    for(U n=low;n<high;n++){
        I mid=(I)(n-a);
        while(cursor<len && list[cursor].index<mid) ++cursor;
        FI chosen[6];
        I k=0;
        for(I i=cursor;i>0 && k<6;){
            FI f=list[--i];
            I delta=mid-f.index;
            if(delta>PAD) break;
            I ri=mid+delta;
            if(ri>=2*size) return 3;
            if(composite[ri/2]) continue;
            U p=a+f.index;
            if(p<=ROOT && p*p<=n) break;
            if((k>=1 && (chosen[0].l==f.l || chosen[0].m==f.m)) ||
               (k>=2 && (chosen[1].l==f.l || chosen[1].m==f.m)) ||
               (k>=3 && (chosen[2].l==f.l || chosen[2].m==f.m)) ||
               (k>=4 && (chosen[3].l==f.l || chosen[3].m==f.m)) ||
               (k>=5 && (chosen[4].l==f.l || chosen[4].m==f.m))) continue;
            chosen[k++]=f;
        }
        for(I j=0;j<3;++j){
            if(k<j+4){++fail[j];last[j]=2*n;continue;}
            U d=2ULL*(mid-chosen[j+3].index);
            if(d*d>2*n) wide[j]=2*n;
            else ++shortCount[j];
            if(d>gap[j]){
                gap[j]=d;
                peak[j]=2*n;
                for(I t=0;t<j+4;++t) rec[j][t]=chosen[t];
            }
            U hash=digest[j];
            for(I t=0;t<j+4;++t) hash=(hash^(a+chosen[t].index))*1099511628211ULL;
            digest[j]=hash;
        }
    }
    printf("%llu %llu",low,high);
    for(I j=0;j<3;++j)
        printf(" %llu %llu %llu %llu %llu %llu %llu",shortCount[j],fail[j],last[j],
            wide[j],gap[j],peak[j],digest[j]);
    for(I j=1;j<3;++j)
        for(I t=0;t<j+4;++t)
            printf(" %llu %u %u",peak[j]?a+rec[j][t].index:0,rec[j][t].l,rec[j][t].m);
    printf("\n");
    fflush(0);
    return 0;
}

int main(int argc,char **argv){
    if(argc!=3) return 5;
    U n=strtoull(argv[1],0,10),stop=strtoull(argv[2],0,10);
    if(n<2 || n>=stop || stop>999983222784ULL) return 6;
    I np=init();
    if(np!=78498) return 7;
    for(;n<stop;){
        U end=((n/BLOCK)+1)*BLOCK;
        if(end>stop) end=stop;
        int ret=block(n,end,np);
        if(ret) return ret;
        n=end;
    }
    return 0;
}
