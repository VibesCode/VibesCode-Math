// Second program, written separately: three consecutive powerful numbers in arithmetic progression, up to LIM.
// Generates n = x^2 y^3 for ALL y>=1 (not only squarefree), sorts each value segment, removes duplicates.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <thread>
#include <cmath>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 isqrt(u64 n){u64 r=(u64)sqrtl((long double)n); while((u128)r*r>n) r--; while((u128)(r+1)*(r+1)<=n) r++; return r;}
static u64 LIM; static u64 YMAX; static const int NT=4; static const u64 S=3000000ULL;
static const u64 TH[]={100000000ULL,1000000000000ULL,100000000000000ULL,1000000000000000ULL,10000000000000000ULL,100000000000000000ULL,1000000000000000000ULL,10000000000000000000ULL};
static const int NTH=8;
struct Res{ std::vector<u64> first, last; std::vector<std::array<u64,3>> aps; u64 cnt[NTH]; u64 total; };
#include <array>
static void work(u64 slo, u64 shi, Res* R){ // sqrt-space segments [slo,shi)
  std::vector<u64> cur(YMAX+2); std::vector<u64> buf; buf.reserve(12000000);
  u64 lo0=slo*slo;
  for(u64 y=1;y<=YMAX;y++){ u64 y3=y*y*y; u64 q=(lo0+y3-1)/y3; u64 x=isqrt(q); while((u128)x*x*y3<lo0) x++; if(x==0) x=1; cur[y]=x; }
  for(int i=0;i<NTH;i++) R->cnt[i]=0; R->total=0;
  u64 p0=0,p1=0; int have=0;
  for(u64 s=slo;s<shi;s+=S){
    u64 lo=s*s; u128 hi128=(u128)(s+S)*(s+S); if(s+S>shi) hi128=(u128)shi*shi;
    u128 lim1=(u128)LIM+1; if(hi128>lim1) hi128=lim1; if((u128)lo>=hi128) break;
    u64 hi=(u64)hi128; buf.clear();
    for(u64 y=1;y<=YMAX;y++){ u64 y3=y*y*y; if(y3>=hi) break; u64 x=cur[y];
      while(true){ u128 v=(u128)x*x*y3; if(v>=hi) break; buf.push_back((u64)v); x++; } cur[y]=x; }
    std::sort(buf.begin(),buf.end()); buf.erase(std::unique(buf.begin(),buf.end()),buf.end());
    for(u64 v:buf){ R->total++; for(int i=0;i<NTH;i++) if(v<=TH[i]) R->cnt[i]++;
      if(R->first.size()<2) R->first.push_back(v);
      if(have>=2 && v-p1==p1-p0) R->aps.push_back({p0,p1,v});
      p0=p1; p1=v; if(have<2) have++; }
  }
  if(have>=2){R->last={p0,p1};} else if(have==1){R->last={p1};}
}
int main(int argc,char**argv){ LIM=strtoull(argv[1],0,10); YMAX=1; while((YMAX+1)*(YMAX+1)*(YMAX+1)<=LIM) YMAX++;
  u64 smax=isqrt(LIM)+1; // sqrt-space end (exclusive bound beyond LIM handled by clamp)
  // split sqrt space so each thread has equal counts (counts ~ linear in sqrt)
  Res R[NT]; std::vector<std::thread> T; u64 b[NT+1]; for(int t=0;t<=NT;t++){ b[t]=(smax*t)/NT; b[t]=(b[t]/S)*S; } b[0]=1; b[NT]=smax+1;
  for(int t=0;t<NT;t++) T.emplace_back(work,b[t],b[t+1],&R[t]); for(auto&th:T) th.join();
  std::vector<u64> seq; std::vector<std::array<u64,3>> aps; u64 cnt[NTH]={0}; u64 tot=0;
  // stitch: concatenate boundary elements
  for(int t=0;t<NT;t++){ for(auto&a:R[t].aps) aps.push_back(a); for(int i=0;i<NTH;i++) cnt[i]+=R[t].cnt[i]; tot+=R[t].total; }
  for(int t=0;t+1<NT;t++){ std::vector<u64> w; // last two of t (may need earlier threads if tiny; assume large)
    for(u64 v:R[t].last) w.push_back(v); for(u64 v:R[t+1].first) w.push_back(v);
    for(size_t i=0;i+2<w.size();i++) if(w[i+1]-w[i]==w[i+2]-w[i+1]) aps.push_back({w[i],w[i+1],w[i+2]}); }
  std::sort(aps.begin(),aps.end());
  for(auto&a:aps) printf("AP %llu %llu %llu d=%llu\n",a[0],a[1],a[2],a[1]-a[0]);
  for(int i=0;i<NTH;i++) if(TH[i]<=LIM) printf("COUNT <=%llu : %llu\n",TH[i],cnt[i]);
  printf("LIM=%llu powerful=%llu progressions=%zu\n",LIM,tot,aps.size()); return 0; }
