#include <stdio.h>
#include <stdlib.h>
int main(int c,char**v){ long p=atol(v[1]); int need=atoi(v[2]);
 unsigned *cnt=calloc(p,4); unsigned long f=1;
 for(long j=1;j<p;j++){f=f*j%p;cnt[f]++;}
 long best=0; for(long r=0;r<p;r++) if(cnt[r]>cnt[best]) best=r;
 printf("p=%ld max=%u r=%ld b=",p,cnt[best],best);
 f=1; int k=0; for(long j=1;j<p;j++){f=f*j%p; if((long)f==best){printf("%s%ld",k?",":"",j+1);k++;}} printf("\n");}
