# The Carry-Symmetry Law for Digit-Reversing Multiplication

**Contributed by shad0wtime.** OpenAI assistants developed and drafted the mathematics and its formalizations under the contributor’s direction. This credit is not a claim of personal proof authorship or independent human review.

**Status:** main result fully formalized in Lean 4.37.1.  
[Read the paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean entry point](proof/PositionalNumerals.lean) · [Collection](../../README.md)

## Abstract

In base ten, 4 × 2178 = 8712; the incoming carries are 0, 3, 3, 0. The same pattern of symmetry has an exact test in every base. An existing positive base-b reverse multiple with multiplier m has symmetric incoming carries exactly when m + 1 divides b.

## Result

Let 2 ≤ m < b. Suppose a base-b numeral with positive outside digits is m times its digit reversal. Its incoming carries, read from the units column and excluding the final outgoing zero, form a palindrome if and only if m + 1 divides b. A four-digit example exists for every such divisible pair. In a symmetric multiplication every nonzero carry is m − 1.

## What Lean checks

Lean connects ordinary positional-numeral equality to the column equations in both directions. It also proves that the units digit is q = b/(m + 1), the next digit is q − 1, and their gcd is 1. The separate reformulation involving the highest incoming carry, with its two-digit counterexample, has a written proof but no separate Lean theorem.

**[`SymmetricCarries.numeral_symmetric_iff_dvd`](proof/PositionalNumerals.lean)**

```lean
theorem numeral_symmetric_iff_dvd {L : Nat} {m b : Int} {a : Int → Int}
    (H : ValidDigits L m b a) (prod : ReversalProduct L m b a) :
    Symmetric (L : Int) (canonicalCarries L m b a) ↔ m+1 ∣ b
```

**[`SymmetricCarries.exists_symmetric_iff`](proof/SymmetricCarries.lean)**

```lean
theorem exists_symmetric_iff (m b : Int) (hm : 2 ≤ m) (hb : m < b) :
    (∃ (N : Int) (a c : Int → Int), Columns N m b a c ∧ Symmetric N c)
      ↔ m+1 ∣ b
```

## Original question and sources

Benjamin V. Holt proposed the divisibility criterion; the 2015 revision records it as a conjecture. The criterion is Holt’s, not a new conjecture of this collection.

- [Holt, Some Thoughts on Determining Symmetric Palintiples (revision, 2015)](https://arxiv.org/abs/1410.2356v2)
- [Holt’s original version (2014)](https://arxiv.org/abs/1410.2356v1)

Run `python3 verify.py 01` from the collection root. See the [reproduction guide](../../REPRODUCE.md) for the toolchain and the [release record](../../RELEASE.md) for verification details.
