/* Circuit-cocircuit intersection spectrum of the identically self-dual binary matroid M[G] of a self-dual code C.
   Circuits = cocircuits = supports of minimal nonzero codewords. Reads gen.py output on stdin.
   Prints, for each pair of circuit weights (w1,w2), the set of intersection sizes found, and the overall set.
   Uses the given automorphism generators to reduce the first circuit to orbit representatives. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static int n,k,np; static u64 G[64]; static int perm[8][64];
static int rank_of(u64 *v,int m){ u64 b[64]; int r=0; for(int i=0;i<m;i++){ u64 x=v[i]; for(int j=0;j<r;j++) if((x^b[j])<x) x^=b[j]; if(x){ b[r++]=x; for(int a=r-1;a>0&&b[a]>b[a-1];a--){u64 t=b[a];b[a]=b[a-1];b[a-1]=t;} } } return r; }
static int cmpu(const void*a,const void*b){ u64 x=*(u64*)a,y=*(u64*)b; return x<y?-1:x>y; }
static u64 apply(int p,u64 c){ u64 r=0; while(c){ int i=__builtin_ctzll(c); c&=c-1; r|=1ULL<<perm[p][i]; } return r; }
static long find(u64 *a,long N,u64 x){ long lo=0,hi=N-1; while(lo<=hi){ long m=(lo+hi)/2; if(a[m]==x) return m; if(a[m]<x) lo=m+1; else hi=m-1;} return -1; }
static long *par; static long fnd(long x){ while(par[x]!=x){ par[x]=par[par[x]]; x=par[x]; } return x; }
int main(){
  if(scanf("%d %d",&n,&k)!=2) return 1;
  for(int i=0;i<k;i++){ if(scanf("%lx",&G[i])!=1) return 1; }
  if(scanf("%d",&np)!=1) np=0;
  for(int p=0;p<np;p++) for(int i=0;i<n;i++) if(scanf("%d",&perm[p][i])!=1) return 1;
  u64 full=(n==64)?~0ULL:((1ULL<<n)-1);
  long N=1L<<k; u64 *mins=malloc(sizeof(u64)*N); long M=0; u64 c=0; long wc[65]={0}, mc[65]={0};
  for(long t=1;t<N;t++){ c^=G[__builtin_ctzll(t)]; int w=__builtin_popcountll(c); wc[w]++;
    u64 v[64]; for(int i=0;i<k;i++) v[i]=G[i]&(full&~c);
    if(k-rank_of(v,k)==1){ mins[M++]=c; mc[w]++; } }
  qsort(mins,M,sizeof(u64),cmpu);
  fprintf(stderr,"codewords by weight (all / minimal):\n"); for(int w=0;w<=n;w++) if(wc[w]) fprintf(stderr,"  %d: %ld / %ld\n",w,wc[w],mc[w]);
  /* check automorphisms */
  for(int p=0;p<np;p++) for(long i=0;i<M;i+= (M/1000+1)) if(find(mins,M,apply(p,mins[i]))<0){ fprintf(stderr,"perm %d is not an automorphism\n",p); return 1; }
  par=malloc(sizeof(long)*M); for(long i=0;i<M;i++) par[i]=i;
  for(int p=0;p<np;p++) for(long i=0;i<M;i++){ long j=find(mins,M,apply(p,mins[i])); long a=fnd(i),b=fnd(j); if(a!=b) par[a]=b; }
  long reps=0; static unsigned char seen[65][65][65]; static unsigned char all[65];
  for(long i=0;i<M;i++) if(fnd(i)==i){ reps++; u64 C=mins[i]; int w1=__builtin_popcountll(C);
      for(long j=0;j<M;j++){ int s=__builtin_popcountll(C&mins[j]); seen[w1][__builtin_popcountll(mins[j])][s]=1; all[s]=1; } }
  printf("n=%d k=%d minimal codewords %ld, orbit representatives %ld\n",n,k,M,reps);
  for(int a=0;a<=n;a++) for(int b=0;b<=n;b++){ int any=0; for(int s=0;s<=n;s++) any|=seen[a][b][s]; if(!any) continue;
    printf("w1=%d w2=%d :",a,b); for(int s=0;s<=n;s++) if(seen[a][b][s]) printf(" %d",s); printf("\n"); }
  printf("SPECTRUM:"); for(int s=0;s<=n;s++) if(all[s]) printf(" %d",s); printf("\n");
  printf("Oxley fails at k (k>=4 present, k-2 absent):"); for(int s=4;s<=n;s++) if(all[s]&&!all[s-2]) printf(" %d",s); printf("\n");
  return 0; }
