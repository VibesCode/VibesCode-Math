// Erdos 137, k = 4 and 5: is a product of k consecutive positive integers ever powerful?
// Idea: a prime p >= 5 divides at most one of 5 consecutive integers, so in a solution every member is powerful
// once its factors 2 and 3 are removed ("{2,3}-powerful"). Among 4 consecutive integers one is coprime to 6, so it is
// itself powerful. Enumerate powerful P <= X coprime to 6 (P = a^2 b^3, b squarefree, gcd(ab,6)=1), test the runs of
// {2,3}-powerful numbers around P, then test every window of length 4 and 5 exactly.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned __int128 u128;
static int *pr, np;
static int isq(uint64_t r){uint64_t s=(uint64_t)sqrtl((long double)r);while(s*s>r)s--;while((s+1)*(s+1)<=r)s++;return s*s==r;}
static int pw23(uint64_t m){ // m powerful after removing 2s and 3s
  if(m==0) return 0; while(m%2==0)m/=2; while(m%3==0)m/=3;
  for(int i=0;i<np;i++){uint64_t p=pr[i]; if(p*p*p>m) break; if(m%p==0){m/=p; if(m%p) return 0; while(m%p==0)m/=p;}}
  return m==1 || isq(m);
}
static int v(uint64_t m,int p){int e=0;while(m%p==0){m/=p;e++;}return e;}
static int sqfree(uint64_t b){for(int i=0;i<np;i++){uint64_t p=pr[i];if(p*p>b)break;if(b%(p*p)==0)return 0;}return 1;}
static uint64_t g(uint64_t a,uint64_t b){while(b){uint64_t t=a%b;a=b;b=t;}return a;}
int main(int argc,char**argv){ int K0=argc>2?atoi(argv[2]):4;
  long double Xd=strtold(argv[1],0); uint64_t X=(uint64_t)Xd; int L=1100000;
  char*s=calloc(L,1); pr=malloc(sizeof(int)*L); np=0; for(int i=2;i<L;i++) if(!s[i]){pr[np++]=i; for(long j=(long)i*i;j<L;j+=i) s[j]=1;}
  long cand=0, runs4=0; long sols=0;
  int SL=argc>3?atoi(argv[3]):0, NS=argc>4?atoi(argv[4]):1;
  for(uint64_t b=1; b*b*b<=X; b++){ if(b%2==0||b%3==0||!sqfree(b)) continue; uint64_t b3=b*b*b;
    for(uint64_t a=1; (u128)a*a*b3<=X; a++){ if(a%2==0||a%3==0) continue; if((a/6)%NS!=(uint64_t)SL) continue; if(g(a,b)!=1) {} // a^2b^3 with any a, b sqfree is unique if we allow gcd>1
      uint64_t P=a*a*b3; cand++;
      // window positions: P = n+i, i in 0..4 ; check run of {2,3}-powerful numbers covering P
      int ok[11]; for(int d=0;d<9;d++) ok[d]=-1; ok[4]=1;
#define OK(d) (ok[(d)+4]>=0?ok[(d)+4]:(ok[(d)+4]=((long long)P+(d)>=1)&&pw23(P+(d))))
      for(int k=K0;k<=5;k++) for(int st=-(k-1); st<=0; st++){ // window P+st .. P+st+k-1
        int all=1; for(int t=0;t<k;t++) if(!OK(st+t)) {all=0;break;} if(!all) continue; if(P+st<1) continue;
        runs4++;
        int e2=0,e3=0; for(int t=0;t<k;t++){e2+=v(P+st+t,2);e3+=v(P+st+t,3);}
        if(e2>=2 && e3>=2){ sols++; printf("SOL k=%d n=%lu\n",k,P+st); }
        else printf("NEAR k=%d n=%lu e2=%d e3=%d\n",k,P+st,e2,e3);
      }
    }
  }
  printf("X=%s powerful-coprime-to-6 candidates=%ld windows of {2,3}-powerful=%ld solutions=%ld\n",argv[1],cand,runs4,sols);
}
