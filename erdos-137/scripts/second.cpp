// Second program, written separately for Erdos 137 (k=4,5): list all {2,3}-powerful numbers v = 2^a 3^b x^2 y^3 (gcd(xy,6)=1)
// up to LIM, segment by segment (sorted, deduplicated), and report every run of r>=3 consecutive integers.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <thread>
#include <cmath>
#include <array>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 isqrt(u64 n){u64 r=(u64)sqrtl((long double)n); while(r>0&&(u128)r*r>n) r--; while((u128)(r+1)*(r+1)<=n) r++; return r;}
static u64 LIM; static std::vector<u64> SM; static const int NT=4;
static inline u64 nextc6(u64 x){ while(x%2==0||x%3==0) x++; return x; }
struct Res{ std::vector<u64> first,last; std::vector<std::pair<u64,int>> runs; u64 total; u64 r2; };
static void work(u64 lo0,u64 hiEnd,u64 SEG,Res*R){ // value range [lo0,hiEnd), segment width grows
  struct P{u64 s,y3; u64 x;}; std::vector<P> ps;
  for(u64 s:SM) for(u64 y=1;;y++){ if(y%2==0||y%3==0) continue; u128 sy=(u128)s*y*y*y; if(sy>LIM) break;
      u64 q=(u64)(((u128)lo0+sy-1)/sy); u64 x=isqrt(q); while((u128)x*x*sy<lo0) x++; if(x==0)x=1; x=nextc6(x); ps.push_back({s,(u64)(y*y*y),x}); }
  std::vector<u64> buf; R->total=0; R->r2=0; u64 prev[3]={0,0,0}; int have=0; int runlen=0; u64 runstart=0;
  for(u64 lo=lo0; lo<hiEnd; ){
    u64 w=SEG; if(lo>SEG*100) w=lo/100; u64 hi=(hiEnd-lo<w)?hiEnd:lo+w; buf.clear();
    for(auto&p:ps){ u128 sy=(u128)p.s*p.y3; if(sy>=hi) continue; u64 x=p.x;
      while(true){ u128 v=sy*x*x; if(v>=hi) break; buf.push_back((u64)v); x++; if(x%3==0) x++; if(x%2==0){x++; if(x%3==0)x+=2;} }
      p.x=x; }
    std::sort(buf.begin(),buf.end()); buf.erase(std::unique(buf.begin(),buf.end()),buf.end());
    for(u64 v:buf){ R->total++; if(R->first.size()<4) R->first.push_back(v);
      if(have && v==prev[0]+1){ runlen++; } else { if(runlen>=3) R->runs.push_back({runstart,runlen}); if(runlen==2) R->r2++; runlen=1; runstart=v; }
      prev[0]=v; have=1; R->last.push_back(v); if(R->last.size()>4) R->last.erase(R->last.begin()); }
    lo=hi; }
  if(runlen>=3) R->runs.push_back({runstart,runlen}); if(runlen==2) R->r2++;
}
int main(int argc,char**argv){ LIM=strtoull(argv[1],0,10);
  for(u128 a=1;a<=LIM;a*=2) for(u128 b=a;b<=LIM;b*=3) SM.push_back((u64)b); std::sort(SM.begin(),SM.end());
  u64 sq=isqrt(LIM); Res R[NT]; std::vector<std::thread> T; u64 b[NT+1];
  for(int t=0;t<=NT;t++){ u64 s=sq*t/NT; b[t]=s*s; } b[0]=1; b[NT]=LIM+1;
  for(int t=0;t<NT;t++) T.emplace_back(work,b[t],b[t+1],(u64)20000000ULL,&R[t]); for(auto&th:T) th.join();
  u64 tot=0; std::vector<std::pair<u64,int>> runs; u64 r2=0;
  for(int t=0;t<NT;t++){ tot+=R[t].total; r2+=R[t].r2; for(auto&r:R[t].runs) runs.push_back(r); }
  // seams: report pairs/runs crossing thread boundaries
  for(int t=0;t+1<NT;t++){ std::vector<u64> w=R[t].last; for(u64 v:R[t+1].first) w.push_back(v);
    for(size_t i=0;i+1<w.size();i++) if(w[i+1]==w[i]+1) printf("SEAM consecutive %llu %llu\n",w[i],w[i+1]); }
  std::sort(runs.begin(),runs.end());
  for(auto&r:runs) printf("RUN start=%llu len=%d\n",r.first,r.second);
  printf("LIM=%llu count23powerful=%llu runs_len2=%llu runs_len>=3=%zu\n",LIM,tot,r2,runs.size()); }
