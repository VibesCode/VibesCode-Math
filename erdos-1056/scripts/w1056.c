#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// least prime p with n+1 indices 1<=j<=p-1 sharing j! mod p; print boundaries b=j+1
int main(int argc,char**argv){
  long P=atol(argv[1]);
  char*comp=calloc(P+1,1);
  for(long i=2;i*i<=P;i++) if(!comp[i]) for(long j=i*i;j<=P;j+=i) comp[j]=1;
  unsigned *cnt=malloc(sizeof(unsigned)*(P+1));
  int best=1;
  for(long p=3;p<=P;p++){ if(comp[p]) continue;
    memset(cnt,0,sizeof(unsigned)*p);
    unsigned long f=1; int mx=0; long arg=1;
    for(long j=1;j<p;j++){ f=f*j%p; cnt[f]++; if((int)cnt[f]>mx){mx=cnt[f];arg=f;} }
    while(mx>best){ best++; printf("n=%d p=%ld r=%ld b=",best-1,p,arg);
      // list first best indices with residue arg
      f=1; int c=0; for(long j=1;j<p && c<best;j++){ f=f*j%p; if((long)f==arg){printf("%s%ld",c?",":"",j+1); c++;} }
      printf("\n"); fflush(stdout);}
  }
}
