// Second implementation for the Erdos 931 table. No sliding window: for every window the full sorted list of
// distinct primes is built from scratch and hashed with a polynomial hash (different from t931.c); hits are
// compared element by element. Output format: SOL k1 k2 n1 n2.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint32_t *lp;
static int plist(uint64_t n,int k,uint32_t*o){int c=0;for(int i=1;i<=k;i++){uint64_t m=n+i;while(m>1){uint32_t p=lp[m];int j=0;while(j<c&&o[j]<p)j++;if(j==c||o[j]!=p){memmove(o+j+1,o+j,4*(c-j));o[j]=p;c++;}while(m%p==0)m/=p;}}return c;}
static uint64_t ph(uint32_t*o,int c){uint64_t h=1469598103934665603ULL;for(int i=0;i<c;i++){h=(h^o[i])*1099511628211ULL;}return h^((uint64_t)c<<56);}
typedef struct{uint64_t h;uint32_t n;}E; static int cE(const void*a,const void*b){uint64_t x=((E*)a)->h,y=((E*)b)->h;return x<y?-1:x>y;}
int main(int argc,char**argv){int K=atoi(argv[1]);uint64_t N1=atoll(argv[2]),N2=atoll(argv[3]),M=N2+K+2;
 lp=calloc(M+1,4);for(uint64_t i=2;i<=M;i++)if(!lp[i])for(uint64_t j=i;j<=M;j+=i)if(!lp[j])lp[j]=i;
 uint32_t a[500],b[500];
 for(int k1=3;k1<=K;k1++){E*T=malloc((N1+1)*sizeof(E));for(uint64_t n=0;n<=N1;n++){int c=plist(n,k1,a);T[n].h=ph(a,c);T[n].n=n;}
  qsort(T,N1+1,sizeof(E),cE);
  for(int k2=3;k2<=k1;k2++)for(uint64_t n2=0;n2<=N2;n2++){int cb=plist(n2,k2,b);uint64_t h=ph(b,cb);
    long lo=0,hi=N1;while(lo<hi){long m=(lo+hi)/2;if(T[m].h<h)lo=m+1;else hi=m;}
    for(long t=lo;t<=(long)N1&&T[t].h==h;t++){uint64_t n1=T[t].n;if(n1+k1>n2)continue;int ca=plist(n1,k1,a);if(ca==cb&&!memcmp(a,b,4*ca))printf("SOL %d %d %lu %lu\n",k1,k2,n1,n2);}}
  free(T);fflush(stdout);}
 printf("DONE\n");}
