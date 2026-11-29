// Second program, written separately for Erdos 931: k1>=k2>=3, n1+k1<=n2, primes of (n1+1..n1+k1) == primes of (n2+1..n2+k2).
// XOR-of-random-per-prime hash of the window's prime SET (counts kept per prime), every hit rechecked exactly.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <set>
#include <array>
typedef unsigned long long u64; typedef uint32_t u32;
static std::vector<u32> spf;
static inline u64 hp(u64 p){ u64 z=p*0x9E3779B97F4A7C15ULL+0x1234567ULL; z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31); }
static int primes_of(u64 m, u32* out){ int c=0; while(m>1){ u32 p=spf[m]; out[c++]=p; while(m%p==0) m/=p; } return c; }
static std::set<u32> exact(u64 n,int k){ std::set<u32> s; for(u64 m=n+1;m<=n+k;m++){ u64 x=m; for(u64 p=2;p*p<=x;p++) if(x%p==0){ s.insert(p); while(x%p==0) x/=p; } if(x>1) s.insert(x);} return s; }
struct E{ u64 h; u32 n; int k; bool operator<(const E&o)const{return h<o.h;} };
// slide windows of length k with start n in [0, NMAX]; callback(n, hash)
template<class F> static void slide(int k, u64 NMAX, std::vector<uint8_t>& cnt, F f){
  u32 buf[16]; u64 h=0;
  for(u64 m=1;m<=NMAX+k;m++){
    int c=primes_of(m,buf); for(int i=0;i<c;i++){ if(cnt[buf[i]]++==0) h^=hp(buf[i]); }
    if(m>(u64)k){ u64 r=m-k; c=primes_of(r,buf); for(int i=0;i<c;i++){ if(--cnt[buf[i]]==0) h^=hp(buf[i]); } }
    if(m>=(u64)k){ u64 n=m-k; f(n,h); }
  }
  // clear
  for(u64 m=NMAX+1;m<=NMAX+k;m++){ int c=primes_of(m,buf); for(int i=0;i<c;i++) cnt[buf[i]]=0; }
}
int main(int argc,char**argv){
  u64 N1=strtoull(argv[1],0,10), N2=strtoull(argv[2],0,10); int KMAX=atoi(argv[3]);
  u64 M=N2+KMAX+2; spf.assign(M+1,0); for(u64 i=2;i<=M;i++) if(!spf[i]){ for(u64 j=i;j<=M;j+=i) if(!spf[j]) spf[j]=i; }
  std::vector<uint8_t> cnt(M+1,0);
  std::vector<E> T; T.reserve((N1+1)*(KMAX-2));
  for(int k=3;k<=KMAX;k++) slide(k,N1,cnt,[&](u64 n,u64 h){ T.push_back({h,(u32)n,k}); });
  std::sort(T.begin(),T.end()); fprintf(stderr,"table %zu\n",T.size());
  std::vector<std::array<u64,4>> sol; u64 hits=0;
  for(int k2=3;k2<=KMAX;k2++) slide(k2,N2,cnt,[&](u64 n2,u64 h){
    auto it=std::lower_bound(T.begin(),T.end(),E{h,0,0});
    for(;it!=T.end()&&it->h==h;++it){ if(it->k<k2) continue; if((u64)it->n+it->k>n2) continue; hits++;
      if(exact(it->n,it->k)==exact(n2,k2)) sol.push_back({(u64)it->k,(u64)k2,(u64)it->n,n2}); } });
  std::sort(sol.begin(),sol.end());
  for(auto&s:sol) printf("SOL k1=%llu k2=%llu n1=%llu n2=%llu\n",s[0],s[1],s[2],s[3]);
  printf("TOTAL %zu hits %llu N1=%llu N2=%llu KMAX=%d\n",sol.size(),hits,N1,N2,KMAX); }
