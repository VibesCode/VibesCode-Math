// Erdos 938: three consecutive powerful numbers in arithmetic progression, up to X.
// Every powerful number is uniquely a^2 b^3 with b squarefree; generate all <= X, sort, scan consecutive triples.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static int cmp(const void*a,const void*b){uint64_t x=*(uint64_t*)a,y=*(uint64_t*)b;return x<y?-1:x>y;}
static int sqfree(uint64_t b){for(uint64_t p=2;p*p<=b;p++)if(b%(p*p)==0)return 0;return 1;}
int main(int argc,char**argv){uint64_t X=(uint64_t)strtold(argv[1],0);
 size_t cap=1<<20,n=0; uint64_t*A=malloc(cap*8);
 for(uint64_t b=1;b*b*b<=X;b++){if(!sqfree(b))continue;uint64_t b3=b*b*b;
  for(uint64_t a=1;(u128)a*a*b3<=X;a++){if(n==cap){cap*=2;A=realloc(A,cap*8);}A[n++]=a*a*b3;}}
 qsort(A,n,8,cmp); long c=0;
 for(size_t i=0;i+2<n;i++) if(A[i+1]-A[i]==A[i+2]-A[i+1]){c++;printf("AP %lu %lu %lu d=%lu\n",A[i],A[i+1],A[i+2],A[i+1]-A[i]);}
 printf("X=%s powerful=%zu progressions=%ld\n",argv[1],n,c);}
