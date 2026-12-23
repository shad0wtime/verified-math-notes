# The Second-Largest Carpet in Dudeney’s Five Crescents of Byzantium

**Contributed by shad0wtime.** OpenAI assistants developed and drafted the mathematics and its formalizations under the contributor’s direction. This credit is not a claim of personal proof authorship or independent human review.

**Status:** partial formalization; exact external computation and/or written proof also required.  
[Read the paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean entry point](proof/Main.lean) · [Collection](../../README.md)

## Abstract

The best nonwinning five-queen layouts on an 8 × 8 board fit a square of area 29. Four layouts remain up to symmetry. An exact external census is essential to this all-angle conclusion. The runner-up area is 29 across four symmetry classes (32 labeled layouts). Lean certifies constructions and the fixed-orientation theorem; global exclusions use exact arithmetic outside Lean.

## Result

Mark five unit tiles that cover the 8 × 8 board by queen lines; a square carpet may touch their boundaries but not overlap their interiors. Across layouts the largest optimum is Dudeney’s 32. Excluding the winning orbit, the largest optimum is 29, attained by exactly four symmetry classes, or 32 labeled marked layouts.

## What Lean checks

Lean verifies the 32 actual area-29 constructions, the fixed-orientation classification at every center, and arbitrary-angle separation and normalization. The global upper bound 29, exclusion of all other possible orientations, and the global winner bound and uniqueness require an external exact-arithmetic census. Lean’s global reduction has an explicit finite-census premise, not a proof of that premise.

**[`Crescents.classified_fixed_orientation`](proof/Main.lean)**

```lean
theorem classified_fixed_orientation {Q : Layout} {h k : R}
    (board : Q.Sublist (List.range 64)) (five : Q.length=5) (dom : dominates Q=true)
    (fit : CarpetFits Q 7 3 h k) :
    ∃ P ∈ (copies ++ orbit winner), ∀ i, i∈Q ↔ i∈P
```

**[`Crescents.classification_of_forcing`](proof/Reduction.lean)**

```lean
theorem classification_of_forcing {Q : Layout} {p q h k:R}
    (board : Q.Sublist (List.range 64)) (five : Q.length=5) (dom : dominates Q=true)
    (q0:0≤q) (ord:q≤p) (large:58≤p*p+q*q) (fit:CarpetFits Q p q h k)
    (cert:Forces Q p q h k) :
    p=7 ∧ q=3 ∧ (p*p+q*q)/2=29 ∧ ∃ P ∈ (copies ++ orbit winner), ∀ i, i∈Q ↔ i∈P
```

## Original question and sources

Henry E. Dudeney gave the area-32 winner in Amusements in Mathematics, problem 312. Here “second-largest” ranks optimized marked layouts up to the winning orbit; it does not rank continuously varying placements on one fixed layout.

- [H. E. Dudeney, Amusements in Mathematics, problem 312 and solution (1917)](https://www.gutenberg.org/files/16713/16713-h/16713-h.htm)

Run `python3 verify.py 07` from the collection root. See the [reproduction guide](../../REPRODUCE.md) for the toolchain and the [release record](../../RELEASE.md) for verification details.
