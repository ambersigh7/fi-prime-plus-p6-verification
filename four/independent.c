/* SPDX-License-Identifier: Apache-2.0
   Independent enumeration of X=2n, 2 <= n < 500000000001.
   Pack compositeness in bits. Sweep the non-prime-required coordinate m
   and update a decreasing interval of indices in the prime table.
   Keep the larger prime coordinate when both coordinates are prime.
   The first three choices reproduce the separate near.c output format
   for verification. Continue to a fourth choice. */
#ifdef PORTABLE_HEADERS
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#else
extern int printf(const char *, ...);
extern int fflush(void *);
extern unsigned long long strtoull(const char *, char **, int);
extern void *memset(void *, int, unsigned long long);
#endif

typedef unsigned long long num;
typedef unsigned int index_t;
enum { LIMIT=710000, STEP=1<<22, DIST=1<<20, SPACE=STEP+2*DIST+8 };
static unsigned char not_prime[LIMIT+1];
static index_t table[70000];
static num powers[70000];
static num bits[(SPACE+63)/64];
typedef struct {index_t a,b;} coords;
static coords labels[SPACE/2];
typedef struct {index_t pos,a,b;} row;
static row pool[SPACE/2];

static index_t make_primes(void){
    /* Euler's linear sieve, including a table of exact prime squares. */
    index_t length=0;
    not_prime[0]=not_prime[1]=1;
    for(index_t k=2;k<=LIMIT;++k){
        if(!not_prime[k]){
            if(length==70000) return 0;
            table[length]=k;
            powers[length++]=(num)k*k;
        }
        for(index_t j=0;j<length && (num)table[j]*k<=LIMIT;++j){
            not_prime[k*table[j]]=1;
            if(k%table[j]==0) break;
        }
    }
    return length;
}
static inline int blocked(index_t j){
    return (int)((bits[j/64]>>(j%64))&1ULL);
}
static inline int conflict(row x,row y){ return x.a==y.a || x.b==y.b; }

static int run(num low,num stop,index_t length){
    num left=low>DIST?low-DIST:0;
    if(left%2) --left;
    num right=stop+DIST;
    if(right-left>SPACE || right>(num)LIMIT*LIMIT) return 2;
    index_t width=(index_t)(right-left);
    memset(bits,0,sizeof(bits));
    if(left==0) bits[0]=2; /* 1 is not prime. Only odd arguments are queried. */
    for(index_t j=1;j<length && powers[j]<right;++j){
        index_t q=table[j];
        num div=left/q;
        if(div<q) div=q;
        if(div*q<left) ++div;
        div|=1;
        for(index_t x=(index_t)(div*q-left);x<width;x+=2*q)
            bits[x/64]|=1ULL<<(x%64);
    }
    index_t avail=(index_t)(stop-left);
    memset(labels,0,((avail+1)/2)*sizeof(*labels));
    index_t lo=length,hi=length;
    for(index_t m=1;(num)m*m<stop;++m){
        num mm=(num)m*m;
        while(hi && powers[hi-1]+mm>=stop) --hi;
        while(lo && powers[lo-1]+mm>=left) --lo;
        /* m odd requires a=2. m even requires an odd a. */
        index_t l=(m&1)?0:(lo?lo:1), h=(m&1)?1:hi;
        if((m&1) && (lo!=0 || hi==0)) continue;
        for(index_t j=l;j<h;++j){
            index_t x=(index_t)(powers[j]+mm-left);
            if(x>=avail || !(x&1)) return 3;
            if(!blocked(x) && labels[x/2].a<table[j]) labels[x/2]=(coords){table[j],m};
        }
    }
    index_t used=0;
    for(index_t x=1;x<avail;x+=2){
        coords c=labels[x/2];
        if(c.a){
            num p=left+x;
            if(not_prime[c.a] || (num)c.a*c.a+(num)c.b*c.b!=p || blocked(x)) return 4;
            pool[used++]=(row){x,c.a,c.b};
        }
    }
    num small[2]={0},fail[2]={0},last[2]={0},wide[2]={0},worst[2]={0},arg[2]={0},hash[2]={0};
    row peak[4]={{0}};
    index_t below=0;
    for(num n=low;n<stop;++n){
        index_t mid=(index_t)(n-left);
        while(below<used && pool[below].pos<mid) ++below;
        row pick[4];
        index_t k=0;
        for(index_t j=below;j>0 && k<4;--j){
            row cand=pool[j-1];
            index_t dist=mid-cand.pos;
            if(dist>DIST) break;
            index_t r=2*mid-cand.pos;
            if(r>=width || !(r&1)) return 5;
            if(blocked(r)) continue;
            num p=left+cand.pos;
            if(p<=LIMIT && p*p<=n) break;
            if((k>0 && conflict(cand,pick[0])) || (k>1 && conflict(cand,pick[1])) ||
               (k>2 && conflict(cand,pick[2]))) continue;
            if(p+left+r!=n+n || left+r<=n) return 6;
            pick[k++]=cand;
        }
        for(index_t s=0;s<=1;++s){
            if(k<s+3){++fail[s];last[s]=2*n;continue;}
            num delta=2*(mid-pick[s+2].pos);
            if(delta*delta<=2*n) ++small[s];
            else wide[s]=2*n;
            if(delta>worst[s]){
                worst[s]=delta;arg[s]=2*n;
                if(s) for(index_t j=0;j<4;++j) peak[j]=pick[j];
            }
            for(index_t j=0;j<s+3;++j) hash[s]=(hash[s]^(left+pick[j].pos))*1099511628211ULL;
        }
    }
    printf("%llu %llu",low,stop);
    for(index_t s=0;s<=1;++s)
        printf(" %llu %llu %llu %llu %llu %llu %llu",small[s],fail[s],last[s],wide[s],worst[s],arg[s],hash[s]);
    for(index_t j=0;j<4;++j)
        printf(" %llu %u %u",arg[1]?left+peak[j].pos:0,peak[j].a,peak[j].b);
    printf("\n");
    fflush(0);
    return 0;
}
int main(int argc,char** argv){
    if(argc!=3) return 7;
    num a=strtoull(argv[1],0,10),stop=strtoull(argv[2],0,10);
    if(a<2 || a>=stop || stop>500000000001ULL) return 8;
    index_t count=make_primes();
    if(!count) return 9;
    while(a<stop){
        num b=a-a%STEP+STEP;
        if(b>stop) b=stop;
        int rc=run(a,b,count);
        if(rc) return rc;
        a=b;
    }
    return 0;
}
