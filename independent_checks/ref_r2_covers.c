/* Independent recomputation of the spectral group/singleton covers (p=53).
   DP over a byte array (not a cyclic bitset). Weights rebuilt from scratch. */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef int64_t i64; typedef unsigned __int128 u128;
#define P 53
static i64 inv(i64 a,i64 m){i64 t=0,nt=1,r=m,nr=((a%m)+m)%m;while(nr){i64 q=r/nr,x=t-q*nt;t=nt;nt=x;x=r-q*nr;r=nr;nr=x;}return (t%m+m)%m;}
/* weight of site i in row starting at X-j*P (relative to that factorial): prod_{d=1}^{i}(X-jP+d) mod m */
static i64 F(i64 X,int j,int i,i64 m){i64 x=1%m;for(int d=1;d<=i;d++){i64 f=((X-(i64)j*P+d)%m+m)%m;x=(i64)((u128)x*f%m);}return x;}
static i64 cover(unsigned char *A,i64 q,const i64 *w,int n){memset(A,0,q);A[0]=1;
  unsigned char *B=malloc(q);for(int k=0;k<n;k++){memcpy(B,A,q);i64 a=w[k]%q;for(i64 r=0;r<q;r++)if(B[r])A[(r+a)%q]=1;}free(B);
  i64 c=0;for(i64 r=0;r<q;r++)c+=A[r];return c;}
int main(void){
  i64 p2=P*P,p3=p2*P,p4=p3*P,p5=p4*P; unsigned char *A=malloc(p4); i64 w[64]; int n,ok=1;
  /* singleton anchors, weights prod_{d<=i}(d-P) i.e. X=0, j=1 */
  int rs[4][3]={{2,17,2},{18,33,2},{2,22,3},{23,43,3}};
  for(int k=0;k<4;k++){i64 q=rs[k][2]==2?p2:p3;n=0;for(int i=rs[k][0];i<=rs[k][1];i++)w[n++]=F(0,1,i,q);
    i64 c=cover(A,q,w,n);printf("singleton [%d,%d] mod p^%d: %lld/%lld\n",rs[k][0],rs[k][1],rs[k][2],(long long)c,(long long)q);ok&=c==q;}
  for(int par=0;par<2;par++){n=0;for(int i=par;i<P;i+=2)w[n++]=F(0,4,i,p3);i64 c=cover(A,p3,w,n);
    printf("first row E-4p parity %d mod p^3: %lld/%lld\n",par,(long long)c,(long long)p3);ok&=c==p3;}
  n=0;for(int i=0;i<P;i+=2)w[n++]=F(0,1,i,p4);i64 ce=cover(A,p4,w,n);printf("last row even mod p^4: %lld/%lld\n",(long long)ce,(long long)p4);ok&=ce==p4;
  n=0;for(int i=1;i<P;i+=2)w[n++]=F(0,1,i,p4);i64 co=cover(A,p4,w,n);printf("last row odd mod p^4 missing: %lld\n",(long long)(p4-co));ok&=(p4-co)==1822;
  unsigned char *odd=malloc(p4);memcpy(odd,A,p4);
  int needed=0;
  for(int u=0;u<P;u++){i64 E=p4*u; /* row E-2p weights mod p^5 */
    i64 Fp=F(E,2,P,p5); ok&=(Fp%P==0)&&(Fp%p2!=0);
    int pairs[2][2]={{0,52},{10,28}}; i64 t[2];
    for(int k=0;k<2;k++){i64 s=(F(E,2,pairs[k][0],p5)+F(E,2,pairs[k][1],p5))%p5; ok&=s%P==0; t[k]=(i64)((u128)(s/P)*inv(Fp/P,p4)%p4);}
    if(u==0)printf("u=0 shift t_{0,52} = %lld\n",(long long)t[0]);
    i64 left1=0,left2=0;
    for(i64 g=0;g<p4;g++)if(!odd[g]){int m1=!odd[((g-t[0])%p4+p4)%p4]; if(m1){left1++; if(!odd[((g-t[1])%p4+p4)%p4])left2++;}}
    if(left1)needed++;
    if(u==0) ok&=left1==0; else ok&=left2==0;
    if(left2|| (u==0&&left1)) printf("u=%d uncovered after pairs: %lld\n",u,(long long)left2);
  }
  printf("u values needing second pair {10,28}: %d\n",needed); ok&=needed==14;
  printf("RESULT %s\n",ok?"AGREE":"DISAGREE"); return ok?0:10;}
