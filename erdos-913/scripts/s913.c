// Erdos 913 / OEIS A359747: n such that the exponents in the prime factorisation of n(n+1) are all distinct.
// Idea: at most one exponent can be 1, so n or n+1 is powerful. Enumerate powerful
// P = a^2 b^3 <= X (b squarefree), test n = P-1 and n = P. Factor by trial division to the cube root, then the
// cofactor r (all primes > cube root) is 1, p, p^2, or a product of two primes (rejected: two exponents 1).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned __int128 u128;
static int *pr,np;
static uint64_t mulm(uint64_t a,uint64_t b,uint64_t m){return (u128)a*b%m;}
static uint64_t powm(uint64_t a,uint64_t e,uint64_t m){uint64_t r=1;a%=m;while(e){if(e&1)r=mulm(r,a,m);a=mulm(a,a,m);e>>=1;}return r;}
static int isprime(uint64_t n){if(n<2)return 0;static const uint64_t B[]={2,3,5,7,11,13,17,19,23,29,31,37};for(int i=0;i<12;i++){if(n%B[i]==0)return n==B[i];}
 uint64_t d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}for(int i=0;i<12;i++){uint64_t x=powm(B[i],d,n);if(x==1||x==n-1)continue;int ok=0;for(int r=1;r<s;r++){x=mulm(x,x,n);if(x==n-1){ok=1;break;}}if(!ok)return 0;}return 1;}
static uint64_t isq(uint64_t r){uint64_t s=(uint64_t)sqrtl((long double)r);while(s*s>r)s--;while((s+1)*(s+1)<=r)s++;return s;}
// adds exponents of m to used[] (bitmask of exponents seen); returns 0 on a repeated exponent
static int addexp(uint64_t m,uint64_t*used){
  for(int i=0;i<np;i++){uint64_t p=pr[i]; if(p*p*p>m)break; if(m%p==0){int e=0;while(m%p==0){m/=p;e++;} uint64_t bit=1ULL<<e; if(*used&bit)return 0; *used|=bit;}}
  if(m==1)return 1;
  int e; uint64_t s=isq(m); if(s*s==m && isprime(s)) e=2; else if(isprime(m)) e=1; else return 0;
  uint64_t bit=1ULL<<e; if(*used&bit)return 0; *used|=bit; return 1;}
static int good(uint64_t n){uint64_t used=0; return addexp(n,&used)&&addexp(n+1,&used);}
static int cmp(const void*a,const void*b){uint64_t x=*(uint64_t*)a,y=*(uint64_t*)b;return x<y?-1:x>y;}
int main(int argc,char**argv){uint64_t X=(uint64_t)strtold(argv[1],0);int L=2700000;char*s=calloc(L,1);pr=malloc(4*L);
 for(int i=2;i<L;i++)if(!s[i]){pr[np++]=i;for(long j=(long)i*i;j<L;j+=i)s[j]=1;}
 size_t cap=1<<20,n=0;uint64_t*R=malloc(cap*8);
 for(uint64_t b=1;b*b*b<=X;b++){int sf=1;for(uint64_t p=2;p*p<=b;p++)if(b%(p*p)==0){sf=0;break;}if(!sf)continue;uint64_t b3=b*b*b;
  for(uint64_t a=1;(u128)a*a*b3<=X;a++){uint64_t P=a*a*b3; uint64_t c[2]={P-1,P};
   for(int t=0;t<2;t++){uint64_t m=c[t]; if(m<1||m>X)continue; if(good(m)){if(n==cap){cap*=2;R=realloc(R,cap*8);}R[n++]=m;}}}}
 qsort(R,n,8,cmp); size_t u=0; for(size_t i=0;i<n;i++) if(i==0||R[i]!=R[i-1]) R[u++]=R[i];
 for(size_t i=0;i<u;i++) printf("%zu %lu\n",i+1,R[i]);
 fprintf(stderr,"X=%s terms=%zu\n",argv[1],u);}
