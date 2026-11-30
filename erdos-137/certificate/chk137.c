// Independent checker for the Erdos 137 (k=4,5) certificate. Trusts only: (1) every powerful number is a^2 b^3 with
// b squarefree; (2) a prime p>=5 divides at most one of 5 consecutive integers, so in a powerful product every member
// is powerful apart from 2 and 3; (3) any 4 consecutive integers contain one prime to 6, which must then be powerful.
// For every powerful P<=X prime to 6 and every window of length 4 or 5 inside [1,X] containing P, it requires a member
// m and a prime p>=5 with p|m, p^2 not | m (found among 5..1000, or read from the witness file and re-verified), or
// the window listed as an exception whose product it factors and shows not powerful. Prints PASS or FAIL.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static uint64_t mulm(uint64_t a,uint64_t b,uint64_t m){return (u128)a*b%m;}
static uint64_t powm(uint64_t a,uint64_t e,uint64_t m){uint64_t r=1;a%=m;while(e){if(e&1)r=mulm(r,a,m);a=mulm(a,a,m);e>>=1;}return r;}
static int isprime(uint64_t n){if(n<2)return 0;static const uint64_t W[]={2,3,5,7,11,13,17,19,23,29,31,37};for(int i=0;i<12;i++)if(n%W[i]==0)return n==W[i];
 uint64_t d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}for(int i=0;i<12;i++){uint64_t x=powm(W[i],d,n);if(x==1||x==n-1)continue;int ok=0;for(int r=1;r<s;r++){x=mulm(x,x,n);if(x==n-1){ok=1;break;}}if(!ok)return 0;}return 1;}
typedef struct{uint64_t m,p;}Wt; static Wt*W;static long nw=0; static uint64_t*E;static int*EL;static long ne=0;
static int cw(const void*a,const void*b){uint64_t x=((Wt*)a)->m,y=((Wt*)b)->m;return x<y?-1:x>y;}
static uint64_t SP[200];static int nsp=0;
static int killed(uint64_t m){for(int i=0;i<nsp;i++){uint64_t p=SP[i];if(m%p==0&&(m/p)%p!=0)return 1;}
 long lo=0,hi=nw-1;while(lo<=hi){long mid=(lo+hi)/2;if(W[mid].m==m){uint64_t p=W[mid].p;return p>=5&&isprime(p)&&m%p==0&&(m/p)%p!=0;}if(W[mid].m<m)lo=mid+1;else hi=mid-1;}return 0;}
static int exception_ok(uint64_t n,int L){ // listed and product shown not powerful by exact valuations (n small)
 int ok=0;for(long i=0;i<ne;i++)if(E[i]==n&&EL[i]==L)ok=1;if(!ok||n>1000000)return 0;
 for(uint64_t p=2;p<=n+L;p++){if(!isprime(p))continue;int e=0;for(int t=0;t<L;t++){uint64_t m=n+t;while(m%p==0){m/=p;e++;}}if(e==1)return 1;}return 0;}
int main(int argc,char**argv){uint64_t X=(uint64_t)strtold(argv[1],0);FILE*f=fopen(argv[2],"r");char c;uint64_t x,y;
 for(uint64_t p=5;p<=1000;p++)if(isprime(p))SP[nsp++]=p;
 W=malloc(sizeof(Wt)*60000000);E=malloc(8*1000);EL=malloc(4*1000);
 while(fscanf(f," %c %lu %lu",&c,&x,&y)==3){if(c=='W'){W[nw].m=x;W[nw].p=y;nw++;}else if(c=='E'){E[ne]=x;EL[ne]=(int)y;ne++;}}
 qsort(W,nw,sizeof(Wt),cw);long cand=0,windows=0,bad=0;
 for(uint64_t b=1;b*b*b<=X;b++){if(b%2==0||b%3==0)continue;int sf=1;for(uint64_t p=2;p*p<=b;p++)if(b%(p*p)==0){sf=0;break;}if(!sf)continue;uint64_t b3=b*b*b;
  for(uint64_t a=1;(u128)a*a*b3<=X;a++){if(a%2==0||a%3==0)continue;uint64_t P=a*a*b3;cand++;signed char k[9];for(int i=0;i<9;i++)k[i]=-1;
   for(int L=4;L<=5;L++)for(int st=-(L-1);st<=0;st++){if((int64_t)P+st<1||P+st+L-1>X)continue;windows++;int cov=0;
     for(int t=0;t<L&&!cov;t++){int d=st+t;if(d==0)continue;if(k[d+4]<0)k[d+4]=killed(P+d);if(k[d+4])cov=1;}
     if(!cov&&!exception_ok(P+st,L)){bad++;printf("UNCOVERED n=%lu L=%d\n",P+st,L);}}}}
 printf("X=%s candidates=%ld windows=%ld witnesses_read=%ld exceptions_read=%ld uncovered=%ld %s\n",argv[1],cand,windows,nw,ne,bad,bad?"FAIL":"PASS");}
