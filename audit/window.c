// Audit B. Each byte marks one odd candidate, from lo through hi+maxgap.
// The sieve and checker receive lengths in odd positions.
#include <stdint.h>
#include <string.h>

void sieve(unsigned char *prime, uint64_t lo, uint64_t size,
           const uint32_t *primes, uint64_t n) {
    memset(prime, 1, size);
    for (uint64_t j=0; j<n; ++j) {
        uint64_t r=primes[j], q=r*r;
        if (q >= lo+2*size) break;
        if (q < lo) q = (lo+r-1)/r*r;
        if (!(q&1)) q+=r;
        for (uint64_t i=(q-lo)/2;i<size;i+=r) prime[i]=0;
    }
}

// Return size or the first index needing a new interval test. Include that
// index in the count when returning. Line units are 2^-32 per odd position.
uint64_t search(const unsigned char *p, uint64_t size, uint64_t delta,
                uint64_t start, uint64_t margin, uint64_t slope, uint64_t *rank) {
    uint64_t added=0;
    for (uint64_t i=start;i<size;) {
        uint64_t end=i+256;
        if (end>size) end=size;
        uint64_t n=0;
        for (uint64_t k=i;k<end;k++) n+=p[k]&p[k+delta];
        if (((added+n)<<32) > margin+slope*(i-start)) {
            for (uint64_t k=i;k<end;k++) {
                if (p[k] && p[k+delta]) {
                    added++;
                    if ((added<<32)>margin+slope*(k-start)) {
                        *rank+=added;
                        return k;
                    }
                }
            }
        } else added+=n;
        i=end;
    }
    *rank+=added;
    return size;
}
