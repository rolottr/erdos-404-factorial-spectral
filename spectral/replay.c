/* Direct checkpoint at the actual endpoints. Run with masks.txt on stdin. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {P=53, Q=P*P*P*P};
static int list[Q], holes[Q];
static unsigned char used[Q];

static long long power(int d) {
    long long v=1;
    while (d--) v*=P;
    return v;
}

static void demand(int ok) {
    if (!ok) {
        fputs("invalid finite cover\n", stderr);
        exit(10);
    }
}

static int fill(int parity) {
    int w=1, n=1;
    for (int i=0;i<Q;i++) used[i]=0;
    used[0]=1;
    list[0]=0;
    for (int i=0;i<P;i++) {
        if (i%2==parity) {
            for (int j=n-1;j>=0;j--) {
                int a=(list[j]+w)%Q;
                if (!used[a]) {
                    used[a]=1;
                    list[n++]=a;
                }
            }
        }
        w=w*(P-1-i)%Q;
        if (w) w=Q-w;
    }
    return n;
}

static void pairs(void) {
    demand(fill(0)==Q);
    int n=Q-fill(1), m=0;
    for (int j=0;j<Q;j++) if (!used[j]) holes[m++]=j;
    demand(m==n && n==1822);
    for (int u=0;u<P;u++) {
        long long start=(u+P)*(long long)Q-2*P, mod=power(5);
        long long w[P+1]={1};
        for (int i=1;i<=P;i++) w[i]=(__int128)w[i-1]*(start+i)%mod;
        long long c=w[P]/P, a=(w[0]+w[52])/P, b=(w[10]+w[28])/P;
        demand(w[P]%P==0 && c%P && (w[0]+w[52])%P==0 && (w[10]+w[28])%P==0);
        for (int i=0;i<n;i++) used[c*holes[i]%Q]=2;
        int left=0;
        for (int i=0;i<n;i++) {
            long long x=c*holes[i]%Q;
            if (used[(x+3*Q-a)%Q]==2) {
                left++;
                demand(u && used[(x+3*Q-b)%Q]!=2);
            }
        }
        for (int i=0;i<n;i++) used[c*holes[i]%Q]=0;
        printf("shift %d %d\n",u,left);
    }
}

int main(void) {
    pairs();
    int side, hit[2][P][P]={0};
    unsigned long long m;
    while (scanf("%d %llu",&side,&m)==2) {
        demand((side==0 || side==1) && m<(1ULL<<P));
        if (side) demand(!(m & ((1ULL<<26)|(1ULL<<52))));
        for (int u=0;u<P;u++) {
            long long base=(P+u)*power(5)-4*P, w=1, s=0;
            for (int i=0;i<3*P;i++) {
                int j=i-P;
                if (j>=0 && j%2==side && ((m>>(j/2))&1)) s+=w;
                w=(__int128)w*(base+i+1)%power(8);
            }
            demand(s%power(7)==0);
            int digit=s/power(7)%P;
            hit[side][u][digit]=1;
            printf("mask %d %llu %d %d\n",side,m,u,digit);
        }
    }
    demand(feof(stdin));
    for (int b=0;b<2;b++) for (int u=0;u<P;u++) for (int j=0;j<P;j++) demand(hit[b][u][j]);
    return 0;
}
