// Second program, written separately, for A359747 / Erdos 913: n with all exponents of n(n+1) distinct, n <= LIM.
// One of n, n+1 is powerful; for each powerful P (x^2 y^3, deduplicated) test n=P-1 and n=P by FULL factorisation
// (deterministic Miller-Rabin + Pollard-Brent rho) of n and n+1.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <map>
#include <cmath>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static inline u64 mulm(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powm(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulm(r,a,m);a=mulm(a,a,m);e>>=1;}return r;}
static bool isprime(u64 n){ if(n<2) return false; for(u64 p:{2,3,5,7,11,13,17,19,23,29,31,37}){ if(n%p==0) return n==p; }
  u64 d=n-1; int s=0; while(!(d&1)){d>>=1;s++;}
  for(u64 a:{2,3,5,7,11,13,17,19,23,29,31,37}){ u64 x=powm(a,d,n); if(x==1||x==n-1) continue; bool ok=false; for(int r=1;r<s;r++){ x=mulm(x,x,n); if(x==n-1){ok=true;break;} } if(!ok) return false; } return true; }
static u64 gcdu(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
static u64 rho(u64 n){ if(n%2==0) return 2; for(u64 c=1;;c++){ u64 y=2,x=2,g=1,q=1,ys=2; u64 m=128; u64 r=1;
  do{ x=y; for(u64 i=0;i<r;i++) y=(mulm(y,y,n)+c)%n; u64 k=0; do{ ys=y; for(u64 i=0;i<std::min(m,r-k);i++){ y=(mulm(y,y,n)+c)%n; q=mulm(q,(x>y?x-y:y-x),n);} g=gcdu(q,n); k+=m; }while(k<r&&g==1); r*=2; }while(g==1);
  if(g==n){ do{ ys=(mulm(ys,ys,n)+c)%n; g=gcdu((x>ys?x-ys:ys-x),n);}while(g==1); } if(g!=n) return g; } }
static void fac(u64 n,std::map<u64,int>&f){ if(n==1) return; for(u64 p=2;p<100&&p*p<=n;p++) while(n%p==0){f[p]++;n/=p;} if(n==1) return;
  if(isprime(n)){f[n]++;return;} u64 d=rho(n); fac(d,f); fac(n/d,f); }
static bool good(u64 n){ std::map<u64,int> f; fac(n,f); fac(n+1,f); std::vector<int> e; for(auto&kv:f) e.push_back(kv.second); std::sort(e.begin(),e.end()); for(size_t i=1;i<e.size();i++) if(e[i]==e[i-1]) return false; return true; }
int main(int argc,char**argv){ u64 LIM=strtoull(argv[1],0,10); std::vector<u64> P;
  for(u64 y=1;y*y*y<=LIM+1;y++){ u64 y3=y*y*y; for(u64 x=1;(u128)x*x*y3<=LIM+1;x++) P.push_back(x*x*y3); }
  std::sort(P.begin(),P.end()); P.erase(std::unique(P.begin(),P.end()),P.end()); fprintf(stderr,"powerful<=LIM+1: %zu\n",P.size());
  std::vector<u64> C; for(u64 p:P){ if(p>=2&&p-1<=LIM) C.push_back(p-1); if(p<=LIM) C.push_back(p); }
  std::sort(C.begin(),C.end()); C.erase(std::unique(C.begin(),C.end()),C.end());
  std::vector<u64> out(C.size()); std::vector<char> ok(C.size());
  #pragma omp parallel for schedule(dynamic,4096)
  for(long i=0;i<(long)C.size();i++) ok[i]=(C[i]>=1)&&good(C[i]);
  u64 idx=0; for(size_t i=0;i<C.size();i++) if(ok[i]) printf("%llu %llu\n",++idx,C[i]); fprintf(stderr,"terms %llu\n",idx); }
