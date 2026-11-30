// Certificate generator for Erdos 913 / A359747 up to X. Candidates: n = P-1 and n = P for every powerful P <= X+1.
// For each candidate: if all exponents of n(n+1) are distinct, write "T n p e p e ..." (full factorisation of n(n+1));
// otherwise, if the checker cannot find two primes <= B with equal positive exponent, write "W n p q" (two distinct
// primes with equal exponent in n(n+1)).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
#ifndef BB
#define BB 1000
#endif
static uint64_t mulm(uint64_t a,uint64_t b,uint64_t m){return (u128)a*b%m;}
static uint64_t powm(uint64_t a,uint64_t e,uint64_t m){uint64_t r=1;a%=m;while(e){if(e&1)r=mulm(r,a,m);a=mulm(a,a,m);e>>=1;}return r;}
static int isprime(uint64_t n){if(n<2)return 0;static const uint64_t W[]={2,3,5,7,11,13,17,19,23,29,31,37};for(int i=0;i<12;i++)if(n%W[i]==0)return n==W[i];
 uint64_t d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}for(int i=0;i<12;i++){uint64_t x=powm(W[i],d,n);if(x==1||x==n-1)continue;int ok=0;for(int r=1;r<s;r++){x=mulm(x,x,n);if(x==n-1){ok=1;break;}}if(!ok)return 0;}return 1;}
static uint64_t gcd(uint64_t a,uint64_t b){while(b){uint64_t t=a%b;a=b;b=t;}return a;}
static uint64_t rho(uint64_t n){if(n%2==0)return 2;for(uint64_t c=1;;c++){uint64_t x=2,y=2,d=1;while(d==1){x=(mulm(x,x,n)+c)%n;y=(mulm(y,y,n)+c)%n;y=(mulm(y,y,n)+c)%n;d=gcd(x>y?x-y:y-x,n);}if(d!=n)return d;}}
static void factor(uint64_t n,uint64_t*f,int*nf){if(n==1)return;if(isprime(n)){f[(*nf)++]=n;return;}for(uint64_t p=2;p<100;p++)if(n%p==0){f[(*nf)++]=p;factor(n/p,f,nf);return;}uint64_t d=rho(n);factor(d,f,nf);factor(n/d,f,nf);}
static int sp[2000],ns=0;
static int smallpair(uint64_t n){int seen[64]={0};for(int i=0;i<ns;i++){uint64_t p=sp[i];int e=0;uint64_t m=n;while(m%p==0){m/=p;e++;}m=n+1;while(m%p==0){m/=p;e++;}if(e){if(seen[e])return 1;seen[e]=1;}}return 0;}
int main(int argc,char**argv){uint64_t X=(uint64_t)strtold(argv[1],0);
 for(int p=2;p<=BB;p++){int q=1;for(int d=2;d*d<=p;d++)if(p%d==0){q=0;break;}if(q)sp[ns++]=p;}
 long cand=0,T=0,Wn=0;
 for(uint64_t b=1;b*b*b<=X+1;b++){int sf=1;for(uint64_t p=2;p*p<=b;p++)if(b%(p*p)==0){sf=0;break;}if(!sf)continue;uint64_t b3=b*b*b;
  for(uint64_t a=1;(u128)a*a*b3<=X+1;a++){uint64_t P=a*a*b3;uint64_t c[2]={P-1,P};
   for(int t=0;t<2;t++){uint64_t n=c[t];if(n<1||n>X)continue;cand++;
    uint64_t f[128];int nf=0;factor(n,f,&nf);factor(n+1,f,&nf);
    uint64_t pr[64];int ex[64],np=0;for(int i=0;i<nf;i++){int j;for(j=0;j<np;j++)if(pr[j]==f[i])break;if(j==np){pr[np]=f[i];ex[np]=0;np++;}ex[j]++;}
    int i1=-1,i2=-1;for(int i=0;i<np&&i1<0;i++)for(int j=i+1;j<np;j++)if(ex[i]==ex[j]){i1=i;i2=j;break;}
    if(i1<0){printf("T %lu",n);for(int i=0;i<np;i++)printf(" %lu %d",pr[i],ex[i]);printf("\n");T++;}
    else if(!smallpair(n)){printf("W %lu %lu %lu\n",n,pr[i1],pr[i2]);Wn++;}}}}
 fprintf(stderr,"X=%s candidates=%ld terms=%ld stored_witnesses=%ld\n",argv[1],cand,T,Wn);}
