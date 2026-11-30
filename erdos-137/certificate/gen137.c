// Certificate generator for Erdos 137, k = 4 and 5, n + k - 1 <= X.
// For each powerful P <= X prime to 6 and each window of length 4 or 5 containing P, some member m must be "killed":
// a prime p >= 5 with p | m and p^2 not dividing m. The checker finds kills with primes 5..B itself; this program
// writes, for every window the checker cannot close that way, one stored witness "m p" (p prime, found by factoring).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned __int128 u128;
#define B 1000
static int sp[200],ns=0;
static uint64_t mulm(uint64_t a,uint64_t b,uint64_t m){return (u128)a*b%m;}
static uint64_t powm(uint64_t a,uint64_t e,uint64_t m){uint64_t r=1;a%=m;while(e){if(e&1)r=mulm(r,a,m);a=mulm(a,a,m);e>>=1;}return r;}
static int isprime(uint64_t n){if(n<2)return 0;static const uint64_t W[]={2,3,5,7,11,13,17,19,23,29,31,37};for(int i=0;i<12;i++)if(n%W[i]==0)return n==W[i];
 uint64_t d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}for(int i=0;i<12;i++){uint64_t x=powm(W[i],d,n);if(x==1||x==n-1)continue;int ok=0;for(int r=1;r<s;r++){x=mulm(x,x,n);if(x==n-1){ok=1;break;}}if(!ok)return 0;}return 1;}
static uint64_t gcd(uint64_t a,uint64_t b){while(b){uint64_t t=a%b;a=b;b=t;}return a;}
static uint64_t rho(uint64_t n){if(n%2==0)return 2;for(uint64_t c=1;;c++){uint64_t x=2,y=2,d=1;while(d==1){x=(mulm(x,x,n)+c)%n;y=(mulm(y,y,n)+c)%n;y=(mulm(y,y,n)+c)%n;d=gcd(x>y?x-y:y-x,n);}if(d!=n)return d;}}
static void factor(uint64_t n,uint64_t*f,int*nf){if(n==1)return;if(isprime(n)){f[(*nf)++]=n;return;}for(uint64_t p=2;p<100;p++)if(n%p==0){f[(*nf)++]=p;factor(n/p,f,nf);return;}uint64_t d=rho(n);factor(d,f,nf);factor(n/d,f,nf);}
static int smallkill(uint64_t m){for(int i=0;i<ns;i++){uint64_t p=sp[i];if(m%p==0&&(m/p)%p!=0)return 1;}return 0;}
static uint64_t bigkill(uint64_t m){ // a prime p>=5 with v_p(m)=1, or 0 if none
 uint64_t f[80];int nf=0;factor(m,f,&nf);for(int i=0;i<nf;i++){uint64_t p=f[i];if(p<5)continue;int c=0;for(int j=0;j<nf;j++)if(f[j]==p)c++;if(c==1)return p;}return 0;}
int main(int argc,char**argv){uint64_t X=(uint64_t)strtold(argv[1],0);int SL=argc>2?atoi(argv[2]):0,NS=argc>3?atoi(argv[3]):1;
 for(int p=5;p<=B;p++){int q=1;for(int d=2;d*d<=p;d++)if(p%d==0){q=0;break;}if(q)sp[ns++]=p;}
 long cand=0,stored=0,exc=0;
 for(uint64_t b=1;b*b*b<=X;b++){if(b%2==0||b%3==0)continue;int sf=1;for(uint64_t p=5;p*p<=b;p++)if(b%(p*p)==0){sf=0;break;}if(!sf)continue;uint64_t b3=b*b*b;
  for(uint64_t a=1;(u128)a*a*b3<=X;a++){if(a%2==0||a%3==0)continue;if((a/6)%NS!=(uint64_t)SL)continue;uint64_t P=a*a*b3;cand++;
   int k[9];uint64_t w[9];for(int d=-4;d<=4;d++){k[d+4]=0;w[d+4]=0;if(d==0)continue;if((int64_t)P+d<1)continue;k[d+4]=smallkill(P+d);}
   for(int L=4;L<=5;L++)for(int st=-(L-1);st<=0;st++){if((int64_t)P+st<1||P+st+L-1>X)continue;int cov=0;for(int t=0;t<L;t++)if(k[st+t+4]){cov=1;break;}if(cov)continue;
     for(int t=0;t<L&&!cov;t++){int d=st+t;if(d==0)continue;uint64_t m=P+d;if(!w[d+4])w[d+4]=bigkill(m);if(w[d+4]){printf("W %lu %lu\n",m,w[d+4]);stored++;k[d+4]=1;cov=1;}}
     if(!cov){printf("E %lu %d\n",P+st,L);exc++;}}}}
 fprintf(stderr,"X=%s candidates=%ld stored_witnesses=%ld exceptions=%ld\n",argv[1],cand,stored,exc);}
