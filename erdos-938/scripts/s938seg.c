// Erdos 938, segmented: powerful numbers a^2 b^3 (b squarefree) in [L, L+W), sorted per segment; the last two
// numbers of each segment carry into the next, so consecutive triples across boundaries are seen.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned __int128 u128;
static int cmp(const void*a,const void*b){uint64_t x=*(uint64_t*)a,y=*(uint64_t*)b;return x<y?-1:x>y;}
static uint64_t isqrt_(uint64_t v){uint64_t s=(uint64_t)sqrtl((long double)v);while(s&&(u128)s*s>v)s--;while((u128)(s+1)*(s+1)<=v)s++;return s;}
int main(int argc,char**argv){uint64_t X=(uint64_t)strtold(argv[1],0), W=(uint64_t)strtold(argv[2],0);
 uint64_t B=1; while((u128)(B+1)*(B+1)*(B+1)<=X) B++;
 char*sf=malloc(B+1); for(uint64_t i=0;i<=B;i++) sf[i]=1; for(uint64_t p=2;p*p<=B;p++) for(uint64_t j=p*p;j<=B;j+=p*p) sf[j]=0;
 size_t cap=1<<24; uint64_t*A=malloc(cap*8); uint64_t prev[2]; int np=0; long c=0, tot=0;
 for(uint64_t L=1; L<=X; L+=W){ uint64_t R=L+W-1; if(R>X) R=X; size_t n=0;
  for(int i=0;i<np;i++) A[n++]=prev[i];
  for(uint64_t b=1;b<=B;b++){ if(!sf[b]) continue; uint64_t b3=b*b*b; if(b3>R) break;
    uint64_t lo=isqrt_((L-1)/b3); // a^2 b3 >= L  <=> a > sqrt((L-1)/b3)
    for(uint64_t a=lo+1;(u128)a*a*b3<=R;a++){ uint64_t v=a*a*b3; if(v<L) continue; if(n==cap){cap*=2;A=realloc(A,cap*8);} A[n++]=v; } }
  qsort(A,n,8,cmp); tot+=n-np;
  for(size_t i=0;i+2<n;i++) if(A[i+1]-A[i]==A[i+2]-A[i+1]){c++;printf("AP %lu %lu %lu d=%lu\n",A[i],A[i+1],A[i+2],A[i+1]-A[i]);}
  np = n>=2?2:n; for(int i=0;i<np;i++) prev[i]=A[n-np+i];
  fprintf(stderr,"segment to %lu done, progressions so far %ld\n",R,c);
 }
 printf("X=%s powerful=%ld progressions=%ld\n",argv[1],tot,c);}
