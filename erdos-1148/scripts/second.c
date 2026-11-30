// Second program, written separately: n <= N fails iff no x,y,z with x^2+y^2 = n+z^2 and x^2,y^2,z^2 <= n.
#include <stdio.h>
#include <stdlib.h>
int main(){ const long N=1000000, M=2*N; int *mm=malloc(sizeof(int)*(M+1)); for(long i=0;i<=M;i++) mm[i]=1<<30;
 for(long y=0;y*y<=M;y++) for(long x=0;x<=y&&x*x+y*y<=M;x++){ long m=x*x+y*y; if(y<mm[m]) mm[m]=y; }
 long c=0; for(long n=0;n<=N;n++){ int ok=0; for(long z=0;z*z<=n&&!ok;z++){ long m=n+z*z; if((long)mm[m]*mm[m]<=n) ok=1; } if(!ok){ printf("%ld ",n); c++; } }
 printf("\ncount %ld\n",c); }
