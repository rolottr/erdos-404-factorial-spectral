/* Independent verification probes for Erdős #404(iii) (p=53 and small-prime analogs).
   A: for every b in [1,53^4): z0=b/53^4, z_i=-z_{i-1}/i mod 1; max_{i<=11}||z_i|| >= 1/12.
   B: small-prime analogs of the disjoint-lifts interpolation lemma: every signed pattern
      g(X)=sum_{i<K} c_i (X-K+1)_i with c_0=1 vanishes mod p^x on multiples of p
      in at most m-1 classes mod p^L, L=ceil(x/(m-1)), where p^m > e(p+1)!.  */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef int64_t i64;
static i64 inv(i64 a, i64 m){ i64 t=0,nt=1,r=m,nr=((a%m)+m)%m; while(nr){i64 q=r/nr,x=t-q*nt;t=nt;nt=x;x=r-q*nr;r=nr;nr=x;} return (t%m+m)%m; }
static void probeA(void){
  const i64 q=53LL*53*53*53; i64 iv[12]; for(int i=1;i<12;i++) iv[i]=inv(i,q);
  i64 best=q, arg=0;
  for(i64 b=1;b<q;b++){ i64 z=b, w=z<q-z?z:q-z;
    for(int i=1;i<12;i++){ z=(q-z)%q*iv[i]%q; i64 n=z<q-z?z:q-z; if(n>w) w=n; }
    if(w<best){best=w;arg=b;} }
  printf("A quiet-row min_b max_i ||z_i|| = %lld/%lld (b=%lld) ok(>=1/12)=%d\n",(long long)best,(long long)q,(long long)arg,(int)(12*best>=q));
}
static int probeB(int p,int m,int x,int Kmax){
  i64 mod=1; for(int i=0;i<x;i++) mod*=p; int L=(x+m-2)/(m-1); i64 pl=1; for(int i=0;i<L;i++) pl*=p;
  int nE=(int)(mod/p); i64 *W=malloc(sizeof(i64)*nE*Kmax); i64 *g=malloc(sizeof(i64)*nE); char *seen=malloc(pl);
  int worst=0; long pats=0;
  for(int K=1;K<=Kmax;K++){
    for(int e=0;e<nE;e++){ i64 E=(i64)e*p; W[e]=1; for(int i=1;i<K;i++){ i64 f=((E-K+i)%mod+mod)%mod; W[i*nE+e]=W[(i-1)*nE+e]*f%mod; } }
    long tot=1; for(int i=1;i<K;i++) tot*=3;
    for(long code=0;code<tot;code++){ long c=code; for(int e=0;e<nE;e++) g[e]=W[e];
      for(int i=1;i<K;i++){ int d=(int)(c%3)-1; c/=3; if(d) for(int e=0;e<nE;e++) g[e]=(g[e]+d*W[i*nE+e]+mod)%mod; }
      memset(seen,0,pl); int cls=0;
      for(int e=0;e<nE;e++) if(g[e]==0){ i64 r=((i64)e*p)%pl; if(!seen[r]){seen[r]=1;cls++;} }
      if(cls>worst) worst=cls;
      pats++;
      if(cls>m-1){ printf("B VIOLATION p=%d K=%d code=%ld classes=%d\n",p,K,code,cls); return 0; } } }
  printf("B interp p=%d m=%d x=%d L=%d K<=%d patterns=%ld max_classes=%d bound=%d ok=1\n",p,m,x,L,Kmax,pats,worst,m-1);
  free(W);free(g);free(seen); return 1;
}
int main(void){ probeA(); int ok=1;
  ok&=probeB(5,5,5,9); ok&=probeB(5,5,9,6); ok&=probeB(7,6,6,7); ok&=probeB(3,4,4,10);
  return ok?0:10; }
