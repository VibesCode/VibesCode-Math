// Plain search. Lists n <= X with Erdos1141Prop: for all k, k*k < n, gcd(n,k) = 1 -> n - k*k prime.
// Primality by a sieve to X. Independent of the certificate generator (gcd tests, mod-6 lemmas).
#include <stdio.h>
#include <stdlib.h>
static long g(long a,long b){while(b){long t=a%b;a=b;b=t;}return a;}
int main(int c,char**v){long X=atol(v[1]);char*comp=calloc(X+1,1);comp[0]=comp[1]=1;
 for(long i=2;i*i<=X;i++) if(!comp[i]) for(long j=i*i;j<=X;j+=i) comp[j]=1;
 long cnt=0; for(long n=0;n<=X;n++){int ok=1; for(long k=0;k*k<n;k++){ if(g(n,k)==1 && comp[n-k*k]){ok=0;break;} }
   if(ok){printf("%ld ",n);cnt++;}} printf("\ncount=%ld\n",cnt);}
