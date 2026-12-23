# Scoring Bounds for Non-Wrapping Tchuka Ruma

**Contributed by shad0wtime.** OpenAI assistants developed and drafted the mathematics and its formalizations under the contributor’s direction. This credit is not a claim of personal proof authorship or independent human review.

**Status:** partial formalization; exact external computation and/or written proof also required.  
[Read the paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean entry point](proof/profiles/Profile3.lean) · [Collection](../../README.md)

## Abstract

The 1995 experiments found score ceilings for four starting loads. The first three now have complete Lean proofs over all board lengths. The fourth still needs a finite computation outside Lean. For k = 1, 2, 3 the all-length maxima 7, 15, 13 first occur at 11, 20, 24 pits; Lean checks all three profiles. The four-seed result (26 at 35 pits) has mixed evidence.

## Result

With k = 1, 2, 3 seeds in each ordinary pit, the exact global maximum scores are 7, 15, 13, first attained at 11, 20, 24 pits respectively. Lean checks the entire score-versus-length profile in each case. For any k ≥ 1 and achievable r ≥ 1, r scores already fit on a board of at most (k + 1) + (r − 1)(k + 1)(k + 2) pits.

## What Lean checks

At k = 4 Lean verifies a 26-score play on 35 pits and the final obstruction for a specified automaton. The claim that this automaton covers every reachable 26-score board, and that 35 pits is minimal, needs an exact executable replay outside Lean. A separate infinite-history obstruction is formalized, but the full finite-board theorem for a bounded number of descending starts is written-only. Unrestricted boundedness for arbitrary k is not proved.

**[`Profile3.classification`](proof/profiles/Profile3.lean)**

```lean
theorem classification (n : Nat) : ∀ r, Feasible 3 n r ↔ enough n (threshold r)
```

**[`Sowing.Packed.Fourth.conditional_ceiling`](proof/four-seeds/FourSeedConclusion.lean)**

```lean
theorem conditional_ceiling (coverage : EarlierCoverage) {n r b} (play : Play 4 n r b) : r ≤ 26
```

**[`Sowing.Cutoff.linearBoardCutoff`](proof/cutoff/Cutoff.lean)**

```lean
theorem linearBoardCutoff {k n r : Nat} (hk : 0<k) {b : Word} (p : Play k n r b) :
    ∃ m, m ≤ (k+1)+(r-1)*((k+1)*(k+2)) ∧ ∃ b', Play k m r b'
```

## Original question and sources

Paul J. Campbell and Darrah P. Chavey reported the four score values and first attaining lengths experimentally. The contribution is the extension from finite tests to all lengths, not discovery of those numbers.

- [Campbell & Chavey, Tchuka Ruma Solitaire (1995), author-uploaded text](https://www.researchgate.net/publication/242324161_Tchuka_Ruma_Solitaire)

Run `python3 verify.py 05` from the collection root. See the [reproduction guide](../../REPRODUCE.md) for the toolchain and the [release record](../../RELEASE.md) for verification details.
