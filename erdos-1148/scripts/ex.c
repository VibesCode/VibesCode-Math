#include <stdio.h>
#include <stdlib.h>
#include <math.h>
// rep[n]=1 if n = x^2+y^2-z^2 with x^2,y^2,z^2 <= n.
int main(int c,char**v){ long X=atol(v[1]); char*rep=calloc(X+1,1); long cnt=0;
 for(long n=0;n<=X;n++){ long s=(long)sqrtl(n); while(s*s>n)s--; while((s+1)*(s+1)<=n)s++;
   int ok=0;
   for(long z=0;z<=s&&!ok;z++){ long t=n+z*z; // x^2+y^2=t, x,y<=s
     for(long x=0;x<=s;x++){ long r=t-x*x; if(r<0)break; if(r> s*s) continue; long y=(long)sqrtl(r); while(y*y>r)y--; while((y+1)*(y+1)<=r)y++; if(y*y==r){ok=1;break;} } }
   if(!ok){ if(cnt<400) printf("%ld ",n); cnt++; } }
 printf("\ncount=%ld\n",cnt);}
