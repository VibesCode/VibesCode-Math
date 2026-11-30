// Separately written: least k>=1 with n(n+1)...(n+k-1) | (n+k)...(n+2k-1), via Legendre valuations.
#include <stdio.h>
#include <stdlib.h>
static long vf(long m,long p){ long e=0; while(m){ m/=p; e+=m; } return e; } // v_p(m!)
int main(){ const long L=300000; char*c=calloc(L,1); long*P=malloc(sizeof(long)*L); long np=0;
 for(long i=2;i<L;i++) if(!c[i]){ P[np++]=i; for(long j=i*i;j<L;j+=i) c[j]=1; }
 for(long n=1;n<=11;n++){ for(long k=1;;k++){ int ok=1;
   for(long t=0;t<np&&P[t]<=n+k-1;t++){ long p=P[t]; long lhs=vf(n+k-1,p)-vf(n-1,p), rhs=vf(n+2*k-1,p)-vf(n+k-1,p); if(lhs>rhs){ok=0;break;} }
   if(ok){ printf("n=%ld least k=%ld\n",n,k); fflush(stdout); break; } } } }
