// Independent numerical audit A. All counts include the lower member.
// MPFR integral code and coefficient provenance are in mpfr/.
#include "mpfr/certify_li2.hpp"
#include <primesieve.hpp>
#include <gmpxx.h>
#include <algorithm>
#include <bit>
#include <chrono>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <sys/resource.h>
#include <vector>
using namespace std;
using namespace audit002_e3;
using Wide = __uint128_t;
constexpr u64 scale = 1ULL << 40, blockWidth = 1ULL << 22;
constexpr long prec = 128;
const C6Bounds six{{"199521666075239595394029",-76},{"199521666075240788984601",-76}};

mpq_class unpack(const Dyadic& d) {
    mpq_class r(d.numerator);
    if (d.exponent2 < 0) r >>= -d.exponent2;
    else r <<= d.exponent2;
    return r;
}
Wide floor_scaled(const mpq_class& r) {
    mpz_class z = (r.get_num() << 40) / r.get_den();
    if (r < 0 || mpz_sizeinbase(z.get_mpz_t(), 2) > 110)
        throw runtime_error("out of range");
    mpz_class high = z >> 64;
    return (Wide(high.get_ui()) << 64) | z.get_ui();
}
struct Gap {
    u64 d, count=0, first=0, rank=0, direct=0;
    mpq_class lo,hi;
    explicit Gap(u64 gap) : d(gap) {
        if (d < 2 || d > 1000 || d%2) throw runtime_error("invalid gap");
        mpq_class m(1,2);
        u64 t = d;
        while (t%2==0) t/=2;
        for (u64 r=3; r<=t; r+=2) {
            if (t%r) continue;
            m *= mpq_class(r-1,r-2);
            do t/=r; while (t%r==0);
        }
        lo = m*unpack(six.lower);
        hi = m*unpack(six.upper);
    }
    // The derivative decreases. A lower slope at the right end works
    // for every anchor in this segment. Both integers round down.
    void process(u64 base,u64 end,const vector<u64>& flags, const mpq_class& l,
                 const mpq_class& unitSlope, const vector<u64>& levels) {
        u64 anchor=max<u64>(base,2), half=d/2, offset=half/64, shift=half%64;
        Wide value=floor_scaled(lo*l), slope=floor_scaled(lo*unitSlope);
        auto word = [&](u64 i) {
            u64 r=flags[i+offset] >> shift;
            if (shift) r |= flags[i+offset+1] << (64-shift);
            return flags[i] & r;
        };
        auto line=[&](u64 p) {return value + slope*(p-anchor);};
        auto level = upper_bound(levels.begin(),levels.end(),base);
        u64 words = (end-base+127)/128;
        for (u64 i=0; i<words;) {
            u64 j=min(words,i+64);
            u64 left=base+128*i+1, right=min(end,base+128*j);
            if (right < base+128*j || (level!=levels.end() && *level<=right)) {
                j=i+1;
                right=min(end,base+128*j);
            }
            u64 total=0;
            for (u64 k=i;k<j;k++) total+=popcount(word(k));
            if (right < base+128*j) {
                unsigned bits=(right-base-128*i+1)/2;
                if (bits<64) total=popcount(word(i)&((1ULL<<bits)-1));
            }
            while (level!=levels.end() && *level<=right) {
                unsigned bits=(*level-base-128*i+1)/2;
                u64 mask=bits==64 ? ~0ULL : (1ULL<<bits)-1;
                cout<<"level,"<<d<<','<<*level<<','<<count+popcount(word(i)&mask)<<'\n';
                ++level;
            }
            if (!first && total && Wide(count+total)*scale > line(max(left,anchor))) {
                u64 n=count;
                for (u64 k=i;k<j && !first;k++) {
                    for (u64 w=word(k);w;w&=w-1) {
                        u64 p=base+128*k+2*countr_zero(w)+1;
                        if (p>right) break;
                        if (Wide(++n)*scale<=line(p)) continue;
                        auto b=mpfr_li2(p,prec);
                        ++direct;
                        anchor=p;
                        value=floor_scaled(lo*unpack(b.lower));
                        if (Wide(n)*scale<=value) continue;
                        if (hi*unpack(b.upper)>=n) throw runtime_error(
                            "undecided d="+to_string(d)+" p="+to_string(p));
                        first=p;
                        rank=n;
                        break;
                    }
                }
                if (!first && n!=count+total) throw runtime_error("word recount");
            }
            count+=total;
            i=j;
        }
    }
};

int main(int argc,char** argv) try {
    const auto start=chrono::steady_clock::now();
    if (argc<3) throw runtime_error("stream LIMIT d ... < levels");
    const u64 cap=stoull(argv[1]);
    if (cap<2 || cap>10000000000000ULL) throw runtime_error("limit");
    vector<Gap> gaps;
    for (int i=2;i<argc;i++) gaps.emplace_back(stoull(argv[i]));
    vector<u64> levels;
    for (u64 x;cin>>x;) if (x>0 && x<=cap) levels.push_back(x);
    if (!cin.eof() || !is_sorted(levels.begin(),levels.end())) throw runtime_error("levels");
    vector<u64> flags(blockWidth/128+10);
    C6Bounds one{{"1",0},{"1",0}};
    for (u64 base=0;base<cap;base+=blockWidth) {
        u64 end=min(cap,base+blockWidth);
        fill(flags.begin(),flags.end(),0);
        primesieve::iterator it(max<u64>(3,base+1),end+1000);
        for (u64 p=it.next_prime(); p<=end+1000; p=it.next_prime()) {
            u64 idx=(p-base)/2;
            flags[idx/64] |= 1ULL<<(idx%64);
        }
        auto l=unpack(mpfr_li2(max<u64>(2,base),prec).lower);
        auto m=unpack(mpfr_derivative_from_c6_lower(max<u64>(2,end),one,prec).lower);
        for (auto& g:gaps) g.process(base,end,flags,l,m,levels);
        if ((base/blockWidth)%512==0) cerr<<"through "<<end<<" in "
            <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<" s\n";
    }
    for (auto& g:gaps) {
        cout<<"limit,"<<g.d<<','<<cap<<','<<g.count<<'\n';
        if (g.first) cout<<"crossing,"<<g.d<<','<<g.first<<','<<g.rank<<'\n';
        else cout<<"open,"<<g.d<<','<<cap<<','<<g.count<<'\n';
        cerr<<"d="<<g.d<<" direct="<<g.direct<<'\n';
    }
    rusage usage{};
    getrusage(RUSAGE_SELF,&usage);
    cerr<<"seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()
        <<" peak_KiB="<<usage.ru_maxrss<<'\n';
} catch (const exception& e) { cerr<<e.what()<<'\n'; return 1; }
