// Erdos 931 table: all (k1,k2,n1,n2), 3<=k2<=k1<=K, n1<=N1, n1+k1<=n2<=N2, with equal prime sets of
// prod_{i=1..k1}(n1+i) and prod_{j=1..k2}(n2+j). Set hash = sum of random 64-bit values over distinct primes,
// computed by a sliding window with prime counts; every hash hit is re-verified exactly.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint32_t *spf; static uint64_t *rnd; static uint32_t *cnt;
static uint64_t sm(uint64_t*x){uint64_t z=(*x+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static uint64_t H; static void add(uint32_t m,int d){ while(m>1){uint32_t p=spf[m]; if(d>0){ if(cnt[p]++==0) H+=rnd[p]; } else { if(--cnt[p]==0) H-=rnd[p]; } while(m%p==0) m/=p; } }
static int primes_of_window(uint64_t n,int k,uint32_t*out){ int c=0; for(int i=1;i<=k;i++){uint32_t m=n+i; while(m>1){uint32_t p=spf[m]; int f=0; for(int t=0;t<c;t++) if(out[t]==p){f=1;break;} if(!f) out[c++]=p; while(m%p==0)m/=p;}} return c;}
static int cmpu(const void*a,const void*b){uint32_t x=*(uint32_t*)a,y=*(uint32_t*)b;return x<y?-1:x>y;}
static int same(uint64_t n1,int k1,uint64_t n2,int k2){ uint32_t a[400],b[400]; int ca=primes_of_window(n1,k1,a), cb=primes_of_window(n2,k2,b); if(ca!=cb) return 0; qsort(a,ca,4,cmpu); qsort(b,cb,4,cmpu); return memcmp(a,b,4*ca)==0; }
typedef struct{uint64_t h; uint32_t n;} E;
static int cmpE(const void*a,const void*b){uint64_t x=((E*)a)->h,y=((E*)b)->h;return x<y?-1:x>y;}
int main(int argc,char**argv){
  int K=atoi(argv[1]); uint64_t N1=atoll(argv[2]), N2=atoll(argv[3]); uint64_t M=N2+K+2;
  spf=calloc(M+1,4); for(uint64_t i=2;i<=M;i++) if(!spf[i]) for(uint64_t j=i;j<=M;j+=i) if(!spf[j]) spf[j]=i;
  rnd=malloc((M+1)*8); uint64_t s=12345; for(uint64_t i=0;i<=M;i++) rnd[i]=sm(&s);
  cnt=calloc(M+1,4);
  long total=0;
  for(int k1=3;k1<=K;k1++){
    E*T=malloc((N1+1)*sizeof(E)); memset(cnt,0,(M+1)*4); H=0;
    for(int i=1;i<=k1;i++) add(i,1);
    for(uint64_t n=0;n<=N1;n++){ T[n].h=H; T[n].n=n; add(n+1,-1); add(n+k1+1,1); }
    qsort(T,N1+1,sizeof(E),cmpE);
    for(int k2=3;k2<=k1;k2++){
      memset(cnt,0,(M+1)*4); H=0; long c=0;
      for(int i=1;i<=k2;i++) add(i,1);
      for(uint64_t n2=0;n2<=N2;n2++){
        // binary search H in T
        long lo=0,hi=N1; while(lo<hi){long mid=(lo+hi)/2; if(T[mid].h<H) lo=mid+1; else hi=mid;}
        for(long t=lo;t<=(long)N1 && T[t].h==H;t++){ uint64_t n1=T[t].n; if(n1+k1<=n2 && same(n1,k1,n2,k2)){ printf("SOL k1=%d k2=%d n1=%lu n2=%lu\n",k1,k2,n1,n2); c++; } }
        add(n2+1,-1); add(n2+k2+1,1);
      }
      printf("COUNT k1=%d k2=%d n1<=%lu n2<=%lu : %ld\n",k1,k2,N1,N2,c); fflush(stdout); total+=c;
    }
    free(T);
  }
  printf("TOTAL %ld\n",total);
}
