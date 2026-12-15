/* Finite witness search, separate from the Lean proofs. Apache-2.0.
   Scan X=2n, first <= n < stop, 2 <= n <= 10^12-2^24.
   Each success gives 3 distinct FI primes p < n with 2n-p prime.
   The first and second coordinates must each be different across rows.
   The search is greedy: failure need not be a mathematical exception. */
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
    U pass=0,unmatched=0,lastfail=0,lastwide=0,worst=0,where=0,hash=0;
    FI record[3]={{0,0,0}};
    for(U n=low;n<high;n++){
        I mid=(I)(n-a);
        while(cursor<len && list[cursor].index<mid) ++cursor;
        FI chosen[3];
        I count=0;
        for(I i=cursor;i;){
            FI f=list[--i];
            I delta=mid-f.index;
            if(delta>PAD) break;
            I ri=mid+delta;
            if(ri>=2*size) return 3;
            if(composite[ri/2]) continue;
            U p=a+f.index;
            /* All three p exceed sqrt(n); all l are smaller than sqrt(n). */
            if(p<=ROOT && p*p<=n) break;
            if(count && (chosen[0].l==f.l || chosen[0].m==f.m)) continue;
            if(count==2 && (chosen[1].l==f.l || chosen[1].m==f.m)) continue;
            if((U)f.l*f.l+(U)f.m*f.m!=p || small[f.l] || f.l<2 ||
               composite[f.index/2] || !(p&1) || !((a+ri)&1) || p+a+ri!=2*n) return 4;
            chosen[count++]=f;
            if(count==3){
                U gap=2ULL*delta;
                if(gap*gap>2*n) lastwide=2*n;
                else pass++;
                if(gap>worst){
                    worst=gap;where=2*n;
                    for(I t=0;t<3;t++) record[t]=chosen[t];
                }
                for(I t=0;t<3;t++) hash=(hash^(a+chosen[t].index))*1099511628211ULL;
                break;
            }
        }
        if(count<3){unmatched++;lastfail=2*n;}
    }
    printf("%llu %llu %llu %llu %llu %llu %llu %llu %llu",low,high,pass,unmatched,lastfail,lastwide,worst,where,hash);
    for(I j=0;j<3;j++) printf(" %llu %u %u",a+record[j].index,record[j].l,record[j].m);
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
