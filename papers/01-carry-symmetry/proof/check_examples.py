"""Definition-level finite regression for Holt's symmetric-carry theorem.
No theorem is assumed when finding examples. The exhaustive finite search does
not replace the unbounded mathematical proof. Python 3.9+, standard library."""
from math import gcd
from functools import reduce
from itertools import product


def check(max_base=18, max_length=5, extended_base=10):
    total_words = palintiples = symmetric = false_sufficient = 0
    for b in range(3, max_base + 1):
        # One more digit for bases no greater than extended_base.
        for n in range(2, max_length + 1 + (b <= extended_base)):
            for middle in product(range(b), repeat=n - 2):
                # A genuine example with value > reversal need not have first
                # digit larger than last; do NOT restrict the ordering here.
                for hi in range(1, b):
                    for lo in range(1, b):
                        total_words += 1
                        ds = (hi,) + middle + (lo,)  # most significant first
                        value = rev = 0
                        for a, d in zip(ds, reversed(ds)):
                            value = b * value + a
                            rev = b * rev + d
                        m, remainder = divmod(value, rev)
                        if remainder or not (2 <= m < b):
                            continue
                        palintiples += 1
                        c, incoming = 0, []
                        for digit_in, digit_out in zip(ds, reversed(ds)):
                            incoming.append(c)
                            c, actual = divmod(m * digit_in + c, b)
                            assert actual == digit_out
                        assert c == 0
                        symmetric_here = incoming == list(reversed(incoming))
                        assert symmetric_here == (b % (m + 1) == 0)
                        extremes = all(x in (0, m - 1) for x in incoming)
                        assert symmetric_here == (extremes and incoming[-1] == 0)
                        if extremes and not symmetric_here:
                            false_sufficient += 1
                        if symmetric_here:
                            symmetric += 1
                            assert extremes and reduce(gcd, ds) == 1
                            q = b // (m + 1)
                            assert ds[-1] == q and ds[-2] == q - 1
    return total_words, palintiples, symmetric, false_sufficient


if __name__ == "__main__":
    print("words, palintiples, symmetric, nonsymmetric all-extreme:", *check())
