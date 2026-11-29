// Second program for Erdos 137 (k=4,5): build the full sorted list of {2,3}-powerful numbers <= X directly as
// 2^a 3^b P with P = c^2 d^3 powerful, gcd(cd,6)=1, d squarefree (no factoring at all), then report every run of
// k consecutive integers in the list and test the exponents of 2 and 3 in the product.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static int cmp(const void*a,const void*b){uint64_t x=*(uint64_t*)a,y=*(uint64_t*)b;return x<y?-1:x>y;}
static int v(uint64_t m,int p){int e=0;while(m%p==0){m/=p;e++;}return e;}
int main(int argc,char**argv){uint64_t X=(uint64_t)strtold(argv[1],0);size_t cap=1<<24,n=0;uint64_t*A=malloc(cap*8);
 for(uint64_t t2=1;t2<=X;t2*=2)for(uint64_t t=t2;t<=X;t*=3){uint64_t Y=X/t;
  for(uint64_t d=1;d*d*d<=Y;d++){if(d%2==0||d%3==0)continue;int sf=1;for(uint64_t p=5;p*p<=d;p++)if(d%(p*p)==0){sf=0;break;}if(!sf)continue;uint64_t d3=d*d*d;
   for(uint64_t c=1;(u128)c*c*d3<=Y;c++){if(c%2==0||c%3==0)continue;if(n==cap){cap*=2;A=realloc(A,cap*8);}A[n++]=c*c*d3*t;}}}
 qsort(A,n,8,cmp);size_t u=0;for(size_t i=0;i<n;i++)if(!u||A[i]!=A[u-1])A[u++]=A[i];
 long runs=0;for(int k=4;k<=5;k++)for(size_t i=0;i+k<=u;i++){if(A[i+k-1]-A[i]!=(uint64_t)k-1)continue;int e2=0,e3=0;for(int j=0;j<k;j++){e2+=v(A[i+j],2);e3+=v(A[i+j],3);}
   runs++;printf("RUN k=%d n=%lu e2=%d e3=%d %s\n",k,A[i],e2,e3,(e2>=2&&e3>=2)?"SOLUTION":"");}
 printf("X=%s {2,3}-powerful=%zu runs=%ld\n",argv[1],u,runs);}
