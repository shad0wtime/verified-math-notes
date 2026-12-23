# The Length Spectrum of the Frogs’ Ring

**Contributed by shad0wtime.** OpenAI assistants developed and drafted the mathematics and its formalizations under the contributor’s direction. This credit is not a claim of personal proof authorship or independent human review.

**Status:** main result fully formalized in Lean 4.37.1.  
[Read the paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean entry point](proof/FrogsRing.lean) · [Collection](../../README.md)

## Abstract

Dudeney gave the minimum for his twelve frogs. The classification gives every possible length of a legal walk ending at the prescribed target, not just its shortest solution. For Dudeney’s 12 frogs the exact length set is 118 + 42h for integers h ≥ 0; the paper also classifies balanced, near-balanced and singleton-opponent populations.

## Result

With n frogs of each color and fixed cyclic endpoint offsets k and ℓ as defined in the paper, every possible walk length, and no other, has the form n² + 2n + (n + 1)(k + ℓ) + n(n + 1)h for integer h ≥ 0. Dudeney’s original endpoint conditions select exactly 118 + 42h.

## What Lean checks

Lean also proves both directions of the listed length formulas when the two populations differ by one and when one frog faces at least three of the other color. The move rules act on individually labeled frogs and one hole. These are walks ending at the target, not first-hitting times or counts of distinct walks. No claim is made for all other unequal populations.

**[`FrogsRing.balanced_spectrum`](proof/FrogsRing.lean)**

```lean
theorem balanced_spectrum {n k l t : Nat} (hn : 0<n) (hk : k<n) (hl : l<n) :
    Attainable n k l t ↔
      ∃ h : Nat, t = n*n+2*n+(n+1)*(k+l)+n*(n+1)*h
```

**[`FrogsRing.near_spectrum`](proof/FrogsUnequal.lean)**

```lean
theorem near_spectrum {p q k l t} (hp : 0<p) (hq : 0<q) (hk : k<p) (hl : l<q)
    (near : p=q+1 ∨ q=p+1) :
    attainablePQ p q k l t ↔ ∃ a b : Nat,
       t=p*q+p+q+(p+1)*k+(q+1)*l+p*(p+1)*a+q*(q+1)*b
```

**[`FrogsRing.singleton_spectrum`](proof/FrogsSingleton.lean)**

```lean
theorem singleton_spectrum {p k t : Nat} (hp : 3≤p) (hk : k<p) :
    attainablePQ p 1 k 0 t ↔ ∃ a b : Nat,
       2*b≤a ∧ a%p=k ∧ t=2*p+1+(p+1)*a+2*b
```

## Original question and sources

Henry E. Dudeney gave the 118-move minimum in The Canterbury Puzzles, problem 48. The exact progression and labeled endpoint classifications are the subject of this note.

- [H. E. Dudeney, The Canterbury Puzzles, problem 48 and its solution](https://www.gutenberg.org/cache/epub/27635/pg27635-images.html)

Run `python3 verify.py 06` from the collection root. See the [reproduction guide](../../REPRODUCE.md) for the toolchain and the [release record](../../RELEASE.md) for verification details.
