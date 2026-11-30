#include <stdio.h>
#include <stdlib.h>
// for n, k: smallest prime p with vU < vL; report max p needed and total Legendre terms
static int pr[2000],np=0;
static long v(long a,long b,long p){long s=0;for(long q=p;q<=b;q*=p){s+=b/q-a/q; if(q>b/p)break;}return s;}
int main(){for(int i=2;np<2000;i++){int ok=1;for(int j=0;j<np&&pr[j]*pr[j]<=i;j++)if(i%pr[j]==0){ok=0;break;}if(ok)pr[np++]=i;}
 long A[]={0,1,5,4,207,206,2475,984,8171,8170,45144,45143,3648830,3648829,7979077,7979076};
 for(int n=1;n<=15;n++){ long a=A[n]; int maxp=0; long hist[8]={0}; long bad=0;
  for(long k=1;k<a;k++){ int f=-1;
    for(int j=0;j<np;j++){long p=pr[j]; long vL=v(n-1,n+k-1,p), vU=v(n+k-1,n+2*k-1,p); if(vU<vL){f=j;break;}}
    if(f<0){bad++;continue;} if(pr[f]>maxp)maxp=pr[f]; int b=0; while((1<<b)<pr[f]&&b<7)b++; hist[b]++; }
  printf("n=%d a=%ld maxp=%d nofail=%ld hist",n,a,maxp,bad); for(int b=0;b<8;b++)printf(" %ld",hist[b]); printf("\n");}
}
