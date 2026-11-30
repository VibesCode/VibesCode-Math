#include <stdio.h>
#include <stdlib.h>
// args: p S b0 b1 ... ; prints for each piece [x,y): x y residue (product of x..y-1 mod p)
int main(int c,char**v){ unsigned long long p=strtoull(v[1],0,10),S=strtoull(v[2],0,10);
 for(int j=3;j+1<c;j++){ unsigned long long a=strtoull(v[j],0,10),b=strtoull(v[j+1],0,10);
  for(unsigned long long x=a;x<b;x+=S){ unsigned long long y=x+S<b?x+S:b, r=1%p;
    for(unsigned long long t=x;t<y;t++) r=(unsigned __int128)r*t%p;
    printf("%d %llu %llu %llu\n",j-3,x,y,r);} } }
