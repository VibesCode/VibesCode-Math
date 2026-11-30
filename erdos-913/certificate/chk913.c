// Independent checker for the Erdos 913 / A359747 certificate up to X. Trusts only: (1) every powerful number is
// a^2 b^3 with b squarefree; (2) if all exponents of n(n+1) are distinct then at most one is 1, and n, n+1 are
// coprime, so n or n+1 is powerful: every term is P-1 or P for a powerful P <= X+1.
// For every such candidate n <= X it requires either a "T" line (a factorisation into distinct primes whose product
// is n(n+1) and whose exponents are distinct) or two distinct primes with equal positive exponent in n(n+1) (found
// among primes <= 10000, or read from a "W" line and re-verified). Then the T set must equal the published list.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128;
static uint64_t mulm(uint64_t a,uint64_t b,uint64_t m){return (u128)a*b%m;}
static uint64_t powm(uint64_t a,uint64_t e,uint64_t m){uint64_t r=1;a%=m;while(e){if(e&1)r=mulm(r,a,m);a=mulm(a,a,m);e>>=1;}return r;}
static int isprime(uint64_t n){if(n<2)return 0;static const uint64_t W[]={2,3,5,7,11,13,17,19,23,29,31,37};for(int i=0;i<12;i++)if(n%W[i]==0)return n==W[i];
 uint64_t d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}for(int i=0;i<12;i++){uint64_t x=powm(W[i],d,n);if(x==1||x==n-1)continue;int ok=0;for(int r=1;r<s;r++){x=mulm(x,x,n);if(x==n-1){ok=1;break;}}if(!ok)return 0;}return 1;}
static int vp(uint64_t n,uint64_t p){int e=0;while(n%p==0){n/=p;e++;}return e;}
static int ev(uint64_t n,uint64_t p){return vp(n,p)+vp(n+1,p);}
typedef struct{uint64_t n,p,q;}Wt;static Wt*W;static long nw=0;static uint64_t*T;static long nt=0;
static int c3(const void*a,const void*b){uint64_t x=*(uint64_t*)a,y=*(uint64_t*)b;return x<y?-1:x>y;}
static uint64_t SP[1300];static int nsp=0;
static int smallpair(uint64_t n){int seen[64]={0};for(int i=0;i<nsp;i++){int e=ev(n,SP[i]);if(e){if(seen[e])return 1;seen[e]=1;}}return 0;}
static long findW(uint64_t n){long lo=0,hi=nw-1;while(lo<=hi){long m=(lo+hi)/2;if(W[m].n==n)return m;if(W[m].n<n)lo=m+1;else hi=m-1;}return -1;}
static long findT(uint64_t n){long lo=0,hi=nt-1;while(lo<=hi){long m=(lo+hi)/2;if(T[m]==n)return m;if(T[m]<n)lo=m+1;else hi=m-1;}return -1;}
int main(int argc,char**argv){uint64_t X=(uint64_t)strtold(argv[1],0);FILE*f=fopen(argv[2],"r");long bad=0;
 for(uint64_t p=2;p<=10000;p++)if(isprime(p))SP[nsp++]=p;
 W=malloc(sizeof(Wt)*80000000);T=malloc(8*30000000);char line[4096];
 while(fgets(line,sizeof line,f)){if(line[0]=='W'){sscanf(line+2,"%lu %lu %lu",&W[nw].n,&W[nw].p,&W[nw].q);nw++;}
  else if(line[0]=='T'){char*s=line+2;uint64_t n=strtoull(s,&s,10);u128 prod=1;uint64_t ps[64];int es[64],k=0,ok=1;
   while(1){while(*s==' ')s++;if(*s=='\n'||!*s)break;uint64_t p=strtoull(s,&s,10);int e=(int)strtol(s,&s,10);ps[k]=p;es[k]=e;k++;if(!isprime(p)||e<1)ok=0;for(int i=0;i<e;i++)prod*=p;}
   for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)if(ps[i]==ps[j]||es[i]==es[j])ok=0;
   if(prod!=(u128)n*(n+1))ok=0; if(!ok){bad++;printf("BAD T %lu\n",n);} else T[nt++]=n;}}
 qsort(W,nw,sizeof(Wt),c3);qsort(T,nt,8,c3);{long u=0;for(long i=0;i<nt;i++)if(!u||T[i]!=T[u-1])T[u++]=T[i];nt=u;}long cand=0,listed=0;
 for(uint64_t b=1;b*b*b<=X+1;b++){int sf=1;for(uint64_t p=2;p*p<=b;p++)if(b%(p*p)==0){sf=0;break;}if(!sf)continue;uint64_t b3=b*b*b;
  for(uint64_t a=1;(u128)a*a*b3<=X+1;a++){uint64_t P=a*a*b3;uint64_t c[2]={P-1,P};
   for(int t=0;t<2;t++){uint64_t n=c[t];if(n<1||n>X)continue;cand++;
    if(findT(n)>=0){listed++;continue;}
    if(smallpair(n))continue;
    long w=findW(n);if(w>=0){uint64_t p=W[w].p,q=W[w].q;if(p!=q&&isprime(p)&&isprime(q)&&ev(n,p)>=1&&ev(n,p)==ev(n,q))continue;}
    bad++;printf("UNRESOLVED %lu\n",n);}}}
 // compare with the published list (argv[3]: lines "index term")
 long pub=0,mism=0;if(argc>3){FILE*g=fopen(argv[3],"r");long i;uint64_t v;while(fscanf(g,"%ld %lu",&i,&v)==2){if(v>X)break;if(pub>=nt||T[pub]!=v)mism++;pub++;}if(pub!=nt)mism++;}
 printf("X=%s candidates=%ld T_verified=%ld W_read=%ld published=%ld mismatches=%ld bad=%ld %s\n",argv[1],cand,nt,nw,pub,mism,bad,(bad||mism)?"FAIL":"PASS");}
