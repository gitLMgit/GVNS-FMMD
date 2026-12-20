#ifdef _WIN32
#ifndef _WIN32_WINNT
#define _WIN32_WINNT 0x0A00
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#undef far
#undef near
#undef small
#endif
#include <bits/stdc++.h>
#include <time.h>
#include <cstdarg>
static FILE* g_out = nullptr;
static void emit(const char* fmt, ...){
    va_list ap;
    va_start(ap, fmt); vprintf(fmt, ap); va_end(ap);
    if(g_out){ va_start(ap, fmt); vfprintf(g_out, fmt, ap); va_end(ap); fflush(g_out); }
    fflush(stdout);
}
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;

static double cpu_now(){
#ifdef _WIN32
    FILETIME c, e, k, u; GetThreadTimes(GetCurrentThread(), &c, &e, &k, &u);
    ULARGE_INTEGER a, b; a.LowPart=k.dwLowDateTime; a.HighPart=k.dwHighDateTime; b.LowPart=u.dwLowDateTime; b.HighPart=u.dwHighDateTime;
    return (double)(a.QuadPart + b.QuadPart) * 1e-7;
#else
    timespec ts; clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts); return (double)ts.tv_sec + ts.tv_nsec * 1e-9;
#endif
}
static string now_hhmm(){ time_t t=time(nullptr); char b[16]; strftime(b,sizeof b,"%H:%M",localtime(&t)); return b; }

static vector<unsigned long long> g_core_masks;
static void detect_cores(){
#ifdef _WIN32
    DWORD len=0; GetLogicalProcessorInformation(nullptr, &len);
    if(len==0) return;
    vector<SYSTEM_LOGICAL_PROCESSOR_INFORMATION> buf(len/sizeof(SYSTEM_LOGICAL_PROCESSOR_INFORMATION)+1);
    if(!GetLogicalProcessorInformation(buf.data(), &len)) return;
    size_t cnt=len/sizeof(SYSTEM_LOGICAL_PROCESSOR_INFORMATION);
    for(size_t i=0;i<cnt;i++) if(buf[i].Relationship==RelationProcessorCore && buf[i].ProcessorMask)
        g_core_masks.push_back((unsigned long long)buf[i].ProcessorMask);
#endif
}
static bool g_pin = true;
static void pin_thread(int t){
#ifdef _WIN32
    if(g_pin && t < (int)g_core_masks.size()) SetThreadAffinityMask(GetCurrentThread(), (DWORD_PTR)g_core_masks[t]);
#else
    (void)t;
#endif
}
static void keep_awake(bool on){
#ifdef _WIN32
    SetThreadExecutionState(on ? (ES_CONTINUOUS | ES_SYSTEM_REQUIRED) : ES_CONTINUOUS);
#if defined(PROCESS_POWER_THROTTLING_CURRENT_VERSION) && (_WIN32_WINNT >= 0x0602)
    if(on){ PROCESS_POWER_THROTTLING_STATE ps; memset(&ps,0,sizeof ps);
        ps.Version=PROCESS_POWER_THROTTLING_CURRENT_VERSION;
        ps.ControlMask=PROCESS_POWER_THROTTLING_EXECUTION_SPEED; ps.StateMask=0;
        SetProcessInformation(GetCurrentProcess(), ProcessPowerThrottling, &ps, sizeof ps); }
#endif
#else
    (void)on;
#endif
}

struct Instance {
    int n=0, nc=0, k=0, D=0;
    vector<double> P; vector<int> cls; vector<int> lo, hi; vector<vector<int>> members;
    inline const double* pt(int i) const { return P.data() + (size_t)i*D; }
    inline double d(int i,int j) const { const double* a=pt(i); const double* b=pt(j); double s=0;
        for(int f=0;f<D;f++){ double t=a[f]-b[f]; s+=t*t; } return sqrt(s); }
    void set_p(int p){ k=p; lo.assign(nc, p/nc); hi.assign(nc, (p+nc-1)/nc); }
};
static Instance load_csv(const string& path){
    ifstream f(path);
    if(!f){ cerr << "Ne mogu da otvorim: " << path << "\n"; exit(1); }
    vector<int> cls; vector<double> P, row; string line; int D=-1; long ln=0;
    while(getline(f, line)){
        ln++;
        if(!line.empty() && line.back()=='\r') line.pop_back();
        if(line.empty()) continue;
        const char* p=line.c_str(); char* e;
        strtol(p, &e, 10);
        if(e==p || *e!=','){ if(cls.empty()) continue;
            cerr << path << ": neispravan red " << ln << "\n"; exit(1); }
        p=e+1; long c=strtol(p, &e, 10);
        if(e==p){ cerr << path << ": neispravna grupa u redu " << ln << "\n"; exit(1); }
        p=e; row.clear();
        while(*p==','){ p++; double v=strtod(p, &e); if(e==p) break; row.push_back(v); p=e; while(*p==' '||*p=='\t') p++; }
        if(row.empty()){ cerr << path << ": nema atributa u redu " << ln << "\n"; exit(1); }
        if(D<0) D=(int)row.size();
        else if((int)row.size()!=D){ cerr << path << ": red " << ln << " ima " << row.size()
                                           << " atributa, a prvi red " << D << "\n"; exit(1); }
        cls.push_back((int)c); P.insert(P.end(), row.begin(), row.end());
    }
    if(cls.empty()){ cerr << path << ": prazan fajl\n"; exit(1); }
    Instance in;
    in.n=(int)cls.size(); in.D=D; in.nc=*max_element(cls.begin(),cls.end())+1; in.cls=cls; in.P.swap(P);
    in.members.assign(in.nc, {}); for(int i=0;i<in.n;i++) in.members[cls[i]].push_back(i);
    return in;
}
static bool feasible_instance(const Instance& in){
    long slo=0, shi=0; for(int c=0;c<in.nc;c++){ slo+=in.lo[c]; shi+=in.hi[c]; }
    if(!(slo<=in.k && in.k<=shi)) return false;
    for(int c=0;c<in.nc;c++) if((int)in.members[c].size()<in.lo[c]) return false; return true;
}
static inline bool can_add(int v, const vector<int>& count, int size, const Instance& in){
    int c=in.cls[v]; if(count[c]>=in.hi[c]) return false;
    int req=0; for(int cc=0;cc<in.nc;cc++) req+=max(0, in.lo[cc]-count[cc]);
    if(count[c]<in.lo[c]) return true; return (in.k - size - 1) >= req;
}
struct Key { vector<double> snn; double total=0.0; };
static inline int cmpKey(const Key& a, const Key& b){
    for(size_t i=0;i<a.snn.size();i++){ if(a.snn[i]>b.snn[i]) return 1; if(a.snn[i]<b.snn[i]) return -1; }
    if(a.total>b.total) return 1; if(a.total<b.total) return -1; return 0;
}
static inline bool improves(const Key& a, const Key& b){
    for(size_t i=0;i<a.snn.size();i++){ if(a.snn[i]>b.snn[i]) return true; if(a.snn[i]<b.snn[i]) return false; }
    return a.total > b.total + 1e-9*(1.0 + fabs(b.total));
}
struct State {
    const Instance* in=nullptr; int n=0; vector<int> S; vector<char> inS; vector<int> cnt;
    vector<double> d1, d2; vector<int> who1, who2;
    double total=0, div=0; Key key;
    mutable vector<int> bSm; mutable vector<double> bBase, bNn, bSnn;

    void init(const Instance& I){ in=&I; n=I.n; inS.assign(n,0); cnt.assign(I.nc,0);
        d1.assign(n,0); d2.assign(n,0); who1.assign(n,-1); who2.assign(n,-1); }
    void set(const vector<int>& S_){ S=S_; fill(inS.begin(),inS.end(),0); fill(cnt.begin(),cnt.end(),0);
        for(int s:S){ inS[s]=1; cnt[in->cls[s]]++; } recompute(); }

    void compute_total(){ const Instance& I=*in; int k=(int)S.size(); total=0;
        for(int a=0;a<k;a++) for(int b=a+1;b<k;b++) total+=I.d(S[a],S[b]); }
    void finish_key(){ int k=(int)S.size(); const double INF=1e18;
        div=INF; for(int s:S) div=min(div,d1[s]);
        key.snn.clear(); key.snn.reserve(k); for(int s:S) key.snn.push_back(d1[s]);
        sort(key.snn.begin(),key.snn.end()); key.total=total; }
    inline void nearest_two(int i){ const Instance& I=*in; const double INF=1e18;
        double b1=INF,b2=INF; int w1=-1,w2=-1;
        for(int s:S){ if(s==i) continue; double dd=I.d(i,s);
            if(dd<b1){ b2=b1; w2=w1; b1=dd; w1=s; } else if(dd<b2){ b2=dd; w2=s; } }
        d1[i]=b1; d2[i]=b2; who1[i]=w1; who2[i]=w2; }

    void recompute(){ const Instance& I=*in; const double INF=1e18;
        fill(d1.begin(),d1.end(),INF); fill(d2.begin(),d2.end(),INF);
        fill(who1.begin(),who1.end(),-1); fill(who2.begin(),who2.end(),-1);
        for(int s:S){
            for(int i=0;i<n;i++){ if(i==s) continue;
                double dd=I.d(i,s);
                if(dd<d1[i]){ d2[i]=d1[i]; who2[i]=who1[i]; d1[i]=dd; who1[i]=s; }
                else if(dd<d2[i]){ d2[i]=dd; who2[i]=s; } } }
        compute_total(); finish_key(); }

    vector<int> critical() const { vector<int> c; for(int s:S) if(d1[s]==div) c.push_back(s); return c; }

    int best_over(int u, const vector<int>& Vc, Key& outKey) const {
        if(Vc.empty()) return -1; const Instance& I=*in; int k=(int)S.size();
        vector<int>& Sm=bSm; Sm.clear(); vector<double>& base=bBase; base.clear(); double S_u=0;
        for(int s:S){ if(s==u) continue; Sm.push_back(s); base.push_back(who1[s]==u ? d2[s] : d1[s]); S_u+=I.d(u,s); }
        vector<double>& nn=bNn; nn.resize(k); vector<double>& snn=bSnn;
        Key& bestK=outKey; bestK.snn.resize(k);
        int bestV=-1; bool have=false; double bestMin=-1;
        const int m=(int)Sm.size();
        for(int v:Vc){
            const double self=(who1[v]==u ? d2[v] : d1[v]);
            const double thr = have ? max(bestMin, div) : div;
            if(self < thr) continue;
            double S_v=0, mn=self; bool cut=false;
            for(int t=0;t<m;t++){ double dv=I.d(Sm[t],v); double x=min(base[t],dv);
                if(x < thr){ cut=true; break; }
                nn[t]=x; S_v+=dv; if(x<mn) mn=x; }
            if(cut) continue;
            nn[k-1]=self;
            if(have && mn<bestMin) continue;
            snn.assign(nn.begin(), nn.end()); sort(snn.begin(),snn.end());
            double tot = total - S_u + S_v;
            int c = 1;
            if(have){ c=0; for(int i=0;i<k && !c;i++){ if(snn[i]>bestK.snn[i]) c=1; else if(snn[i]<bestK.snn[i]) c=-1; }
                      if(!c){ if(tot>bestK.total) c=1; else if(tot<bestK.total) c=-1; } }
            if(c>=0){ bestK.snn.swap(snn); bestK.total=tot; bestMin=bestK.snn[0]; bestV=v; have=true; }
        }
        return bestV;
    }

    void apply(int u,int v){
        for(size_t i=0;i<S.size();i++) if(S[i]==u){ S[i]=v; break; }
        inS[u]=0; inS[v]=1; cnt[in->cls[u]]--; cnt[in->cls[v]]++;
        const Instance& I=*in;
        for(int i=0;i<n;i++){
            if(who1[i]==u || who2[i]==u){ nearest_two(i); }
            else if(i!=v){
                double dd=I.d(i,v);
                if(dd<d1[i]){ d2[i]=d1[i]; who2[i]=who1[i]; d1[i]=dd; who1[i]=v; }
                else if(dd<d2[i]){ d2[i]=dd; who2[i]=v; }
            }
        }
        compute_total();
#ifdef PROVERA
        { vector<double> e1(d1), e2(d2); double et=total; recompute();
          for(int i=0;i<n;i++) if(e1[i]!=d1[i] || e2[i]!=d2[i]){ fprintf(stderr,"PROVERA: d1/d2 se razlikuju za i=%d\n",i); exit(2); }
          if(et!=total){ fprintf(stderr,"PROVERA: total se razlikuje\n"); exit(2); } }
#endif
        finish_key();
    }
};
static vector<int> cand_same_class(const State& st, int u){ const Instance& I=*st.in; vector<int> r; for(int v:I.members[I.cls[u]]) if(!st.inS[v]) r.push_back(v); return r; }
static vector<int> cand_cross_class(const State& st, int u){ const Instance& I=*st.in; int c1=I.cls[u]; vector<int> r; if(st.cnt[c1]-1 < I.lo[c1]) return r;
    for(int c2=0;c2<I.nc;c2++){ if(c2==c1||st.cnt[c2]+1>I.hi[c2]) continue; for(int v:I.members[c2]) if(!st.inS[v]) r.push_back(v); } return r; }
static void vnd(State& st, double hard_end = 1e300){
    while(true){
        while(true){ if(cpu_now() > hard_end) return;
            Key bk=st.key; int bu=-1,bv=-1,v; Key k;
            for(int u:st.critical()){ v=st.best_over(u,cand_same_class(st,u),k); if(v!=-1 && cmpKey(k,bk)>0){ bk=k; bu=u; bv=v; } }
            if(bu==-1 || !improves(bk, st.key)) break; st.apply(bu,bv); }
        if(cpu_now() > hard_end) return;
        Key bk=st.key; int bu=-1,bv=-1,v; Key k;
        for(int u:st.critical()){ v=st.best_over(u,cand_cross_class(st,u),k); if(v!=-1 && cmpKey(k,bk)>0){ bk=k; bu=u; bv=v; } }
        if(bu==-1 || !improves(bk, st.key)) return; st.apply(bu,bv);
    }
}
static void shake(State& st, int j, mt19937& g, double bias=0.3){
    uniform_real_distribution<double> U(0,1); vector<int> cv=st.critical(); unordered_set<int> cs(cv.begin(),cv.end());
    for(int t=0;t<j;t++){ int u;
        if(U(g)<bias && !cs.empty()){ vector<int> cc; for(int x:st.S) if(cs.count(x)) cc.push_back(x); u = cc.empty()? st.S[g()%st.S.size()] : cc[g()%cc.size()]; }
        else u=st.S[g()%st.S.size()];
        vector<int> cand=cand_same_class(st,u); if(cand.empty()) continue; st.apply(u, cand[g()%cand.size()]); cs.erase(u); }
}
static vector<double> eccentricity(const Instance& in){
    int n=in.n; vector<double> ecc(n);
    for(int v=0;v<n;v++){ double far=0; for(int j=0;j<n;j++) far=max(far,in.d(v,j)); ecc[v]=far; }
    return ecc;
}
static vector<int> greedy_construct(const Instance& in, const vector<double>& ecc){
    int n=in.n; vector<int> count(in.nc,0); int seed=-1; double bf=-1;
    for(int v=0;v<n;v++){ if(!can_add(v,count,0,in)) continue; if(ecc[v]>bf){ bf=ecc[v]; seed=v; } }
    vector<int> S{seed}; vector<char> inS(n,0); inS[seed]=1; count[in.cls[seed]]++; vector<double> dmin(n); for(int i=0;i<n;i++) dmin[i]=in.d(seed,i);
    while((int)S.size()<in.k){ int bv=-1; double bs=-1; int sz=(int)S.size(); for(int v=0;v<n;v++){ if(inS[v]||!can_add(v,count,sz,in)) continue; if(dmin[v]>bs){ bs=dmin[v]; bv=v; } }
        S.push_back(bv); inS[bv]=1; count[in.cls[bv]]++; for(int i=0;i<n;i++) dmin[i]=min(dmin[i], in.d(bv,i)); }
    return S;
}
static inline int scaled_jmax(int p){ return max(4, (int)llround(0.2*p)); }

struct BoostCfg {
    bool   on=true;
    double kmax_frac=0.5;
    double kstep_frac=0.1;
    double stall_frac=0.05;
    int    restart=1;
    double rstr_frac=0.5;
};
static BoostCfg g_boost;
static void read_boost_cfg(){
    auto rd=[](const char* k, double& v){ const char* e=getenv(k); if(e) v=atof(e); };
    if(getenv("BOOST")) g_boost.on = atoi(getenv("BOOST"))!=0;
    rd("BOOST_KMAX", g_boost.kmax_frac); rd("BOOST_KSTEP", g_boost.kstep_frac);
    rd("BOOST_STALL", g_boost.stall_frac); rd("BOOST_RSTR", g_boost.rstr_frac);
    if(getenv("BOOST_RESTART")) g_boost.restart = atoi(getenv("BOOST_RESTART"));
}
static vector<int> greedy_random(const Instance& in, mt19937& g){
    int n=in.n; vector<int> count(in.nc,0); vector<int> cand;
    for(int v=0;v<n;v++) if(can_add(v,count,0,in)) cand.push_back(v);
    int seed=cand[g()%cand.size()];
    vector<int> S{seed}; vector<char> inS(n,0); inS[seed]=1; count[in.cls[seed]]++;
    vector<double> dmin(n); for(int i=0;i<n;i++) dmin[i]=in.d(seed,i);
    while((int)S.size()<in.k){ int sz=(int)S.size(); int b[3]={-1,-1,-1}; double bd[3]={-1,-1,-1};
        for(int v=0;v<n;v++){ if(inS[v]||!can_add(v,count,sz,in)) continue; double dv=dmin[v];
            if(dv>bd[0]){ bd[2]=bd[1]; b[2]=b[1]; bd[1]=bd[0]; b[1]=b[0]; bd[0]=dv; b[0]=v; }
            else if(dv>bd[1]){ bd[2]=bd[1]; b[2]=b[1]; bd[1]=dv; b[1]=v; }
            else if(dv>bd[2]){ bd[2]=dv; b[2]=v; } }
        int m=(b[2]>=0)?3:((b[1]>=0)?2:1); int bv=b[g()%m];
        S.push_back(bv); inS[bv]=1; count[in.cls[bv]]++; for(int i=0;i<n;i++) dmin[i]=min(dmin[i], in.d(bv,i)); }
    return S;
}
static vector<int> gvns(const Instance& in, const vector<int>& S0, mt19937& g, int jmax, double time_limit,
                       double t_greedy, double& t_best){
    const double c0 = cpu_now() - t_greedy;
    auto el=[&]{ return cpu_now() - c0; };
    const double hard_end = c0 + time_limit + 60.0;
    State st; st.init(in); st.set(S0); vnd(st, hard_end);
    State best=st;
    int best_nc=(int)best.critical().size(); t_best=el();
    while(el()<time_limit){ int j=1; while(j<=jmax){ st=best; shake(st,j,g); vnd(st, hard_end);
        if(cmpKey(st.key,best.key)>0){
            const int nc=(int)st.critical().size();
            if(st.div>best.div || (st.div==best.div && nc<best_nc)) t_best=el();
            best=st; best_nc=nc; j=1; }
        else j++;
        if(el()>=time_limit) break; } }
    return best.S;
}
static vector<int> gvns_boosted(const Instance& in, const vector<int>& S0, mt19937& g, int jmax, double time_limit,
                                double t_greedy, double& t_best){
    const double c0 = cpu_now() - t_greedy;
    auto el=[&]{ return cpu_now() - c0; };
    const double hard_end = c0 + time_limit + 60.0;
    const int p=in.k;
    const int jbig  = max(jmax, (int)llround(g_boost.kmax_frac*p));
    const int jstep = max(1, (int)llround(g_boost.kstep_frac*p));
    const int rstr  = max(1, (int)llround(g_boost.rstr_frac*p));
    const double stall = g_boost.stall_frac*time_limit;
    State st; st.init(in); st.set(S0); vnd(st, hard_end);
    State best=st, cur=st;
    int best_nc=(int)best.critical().size(); t_best=el();
    int jcap=jmax; double last_impr=el();
    while(el()<time_limit){
        int j=1;
        while(j<=jcap){ st=cur; shake(st,j,g); vnd(st, hard_end);
            if(cmpKey(st.key,cur.key)>0){
                cur=st; j=1; jcap=jmax; last_impr=el();
                if(cmpKey(cur.key,best.key)>0){
                    const int nc=(int)cur.critical().size();
                    if(cur.div>best.div || (cur.div==best.div && nc<best_nc)) t_best=el();
                    best=cur; best_nc=nc; }
            }
            else j++;
            if(el()>=time_limit) break; }
        if(el()>=time_limit) break;
        if(jcap<jbig){ jcap=min(jbig, jcap+jstep); continue; }
        if(g_boost.restart>0 && el()-last_impr >= stall){
            if(g_boost.restart==2){ cur.set(greedy_random(in,g)); }
            else { cur=best; shake(cur, rstr, g, 0.0); }
            vnd(cur, hard_end); jcap=jmax; last_impr=el();
            if(cmpKey(cur.key,best.key)>0){
                const int nc=(int)cur.critical().size();
                if(cur.div>best.div || (cur.div==best.div && nc<best_nc)) t_best=el();
                best=cur; best_nc=nc; }
        }
    }
    return best.S;
}
static double diversity(const vector<int>& S, const Instance& in){ double m=1e18; for(size_t a=0;a<S.size();a++) for(size_t b=a+1;b<S.size();b++) m=min(m,in.d(S[a],S[b])); return m; }
static bool check_feasible(const vector<int>& S, const Instance& in){ if((int)S.size()!=in.k) return false; set<int> u(S.begin(),S.end()); if((int)u.size()!=in.k) return false;
    vector<int> cnt(in.nc,0); for(int s:S) cnt[in.cls[s]]++; for(int c=0;c<in.nc;c++) if(cnt[c]<in.lo[c]||cnt[c]>in.hi[c]) return false; return true; }

int main(int argc, char** argv){
    vector<string> files;
    for(int i=1;i<argc;i++) files.push_back(argv[i]);
    if(files.empty()){
        fprintf(stderr, "Usage: %s instance1.csv [instance2.csv ...]\n", argv[0]);
        return 1;
    }
    vector<int> ps = {10,20,30,40,50};
    if(getenv("PS")){ ps.clear(); const char* q=getenv("PS"); char* e;
        while(*q){ long v=strtol(q,&e,10); if(e==q){ q++; continue; } if(v>0) ps.push_back((int)v); q=e; } }
    const int RUNS = getenv("RUNS") ? max(1,atoi(getenv("RUNS"))) : 24;
    g_pin = !(getenv("PIN") && atoi(getenv("PIN"))==0);
    read_boost_cfg();
    if(g_boost.on) printf("# BOOST: kmax=%.2fp kstep=%.2fp stall=%.2f*TL restart=%d (jacina %.2fp)\n",
                          g_boost.kmax_frac, g_boost.kstep_frac, g_boost.stall_frac, g_boost.restart, g_boost.rstr_frac);
    else printf("# BOOST iskljucen (BOOST=0): isto ponasanje kao vns_brzi_adult.cpp\n");

    detect_cores();
#ifdef _OPENMP
    if(!getenv("OMP_NUM_THREADS")){
        int cores = g_core_masks.empty() ? 8 : (int)g_core_masks.size();
        omp_set_num_threads(max(1, min(cores, RUNS)));
    }
    printf("# OpenMP: %d niti | %d pokretanja po instanci | fizickih jezgara: %s | vezivanje niti: %s\n",
           omp_get_max_threads(), RUNS,
           g_core_masks.empty() ? "?" : to_string(g_core_masks.size()).c_str(),
           (g_pin && !g_core_masks.empty()) ? "da" : "ne");
#else
    printf("# (bez OpenMP - sekvencijalno) | %d pokretanja po instanci\n", RUNS);
#endif
    keep_awake(true);
    const char* outname = getenv("OUT"); if(!outname) outname = "rezultati-100k-large-boosted.txt";
    g_out = fopen(outname, "w");

    emit("%-22s %3s %3s %4s | %9s %9s %10s | %5s | %12s | %s\n",
           "fajl","nc","p","jmax","div(best)","div(avg)","div(worst)","#succ","t","feasibilno");
    emit("%s\n", string(105,'-').c_str());

    for(const string& f : files){
        Instance in = load_csv(f);
        string name=f; size_t sl=name.find_last_of("/\\"); if(sl!=string::npos) name=name.substr(sl+1);
        printf("# [%s] %s: n=%d, atributa=%d, grupa=%d (velicine:", now_hhmm().c_str(), name.c_str(), in.n, in.D, in.nc);
        for(int c=0;c<in.nc;c++) printf(" %d", (int)in.members[c].size());
        printf(")\n# [%s] racunam ekscentricitete (jednom po fajlu)...\n", now_hhmm().c_str()); fflush(stdout);
        const double ce0 = cpu_now();
        const vector<double> ecc = eccentricity(in);
        const double t_ecc = cpu_now() - ce0;
        printf("# [%s] gotovo za %.1f s CPU\n", now_hhmm().c_str(), t_ecc); fflush(stdout);
        for(int p : ps){
            in.set_p(p);
            if(!feasible_instance(in)){
                emit("%-22s %3d %3d | nedopustiva instanca\n", name.c_str(), in.nc, p);
                continue;
            }
            double tl = (in.n<1000) ? 30.0 : (in.n<=10000 ? 60.0 : 600.0);
            if(getenv("TL")) tl=atof(getenv("TL"));
            int jmax = scaled_jmax(p);
            const double cg0 = cpu_now();
            const vector<int> S0 = greedy_construct(in, ecc);
            const double t_greedy = t_ecc + (cpu_now() - cg0);
            printf("# [%s] %s p=%d: krece %d runova po %.0f s CPU\n", now_hhmm().c_str(), name.c_str(), p, RUNS, tl); fflush(stdout);

            vector<double> run_div(RUNS, -1.0), run_tb(RUNS, 0.0);
            vector<char>   run_feas(RUNS, 1);

            #pragma omp parallel
            {
#ifdef _OPENMP
                pin_thread(omp_get_thread_num());
#endif
                #pragma omp for schedule(dynamic)
                for(int r=0; r<RUNS; r++){
                    mt19937 g(1+r);
                    double tb=0;
                    vector<int> S = g_boost.on ? gvns_boosted(in, S0, g, jmax, tl, t_greedy, tb)
                                               : gvns(in, S0, g, jmax, tl, t_greedy, tb);
                    run_div[r]  = diversity(S, in);
                    run_tb[r]   = tb;
                    run_feas[r] = check_feasible(S, in) ? 1 : 0;
                }
            }

            double best_div=-1, worst_div=1e18, sum_div=0, sum_t=0; bool feas_all=true;
            for(int r=0;r<RUNS;r++){
                sum_div += run_div[r]; sum_t += run_tb[r];
                best_div = max(best_div, run_div[r]); worst_div = min(worst_div, run_div[r]);
                feas_all = feas_all && run_feas[r];
            }
            int succ=0; for(int r=0;r<RUNS;r++) if(run_div[r] >= best_div - 1e-9) succ++;
            emit("%-22s %3d %3d %4d | %9.5f %9.5f %10.5f | %5d | %8.6f | %s\n",
                   name.c_str(), in.nc, p, jmax, best_div, sum_div/RUNS, worst_div, succ, sum_t/RUNS, feas_all?"DA":"NE");
            fflush(stdout);
        }
    }
    keep_awake(false);
    return 0;
}
