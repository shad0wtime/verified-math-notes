# Universality of the Great Peg-Solitaire Boards

**Contributed by shad0wtime.** OpenAI assistants developed and drafted the mathematics and its formalizations under the contributor’s direction. This credit is not a claim of personal proof authorship or independent human review.

**Status:** main result fully formalized in Lean 4.37.1.  
[Read the paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean entry point](proof/Great/KernelTheorem.lean) · [Collection](../../README.md)

## Abstract

Choose the empty hole; then name any hole, even the same one, on which the last peg must finish. On every centered Great board with at least 21 holes, both choices can be honored. Every centered Great board with n ≥ 5 rings (4n + 1 holes) permits every ordered pair of starting vacancy and final peg.

## Result

On the centered Great board Gₙ with n ≥ 5 rings and 4n + 1 holes, choose any holes s and t. Starting with all holes except s occupied, a finite sequence of ordinary drawn-line jumps ends with exactly one peg, at t. The holes s and t may coincide.

## What Lean checks

The proof joins ten rings at a time, starting from ten finite base boards. Lean verifies the drawn-line move equivalence and the induction. It checks 18,134 labeled certificate paths comprising 775,530 jumps; those are finite witnesses, not a limit on board size. A separate written corollary about arbitrary centerless annuli of 10k rings is not part of the formal theorem.

**[`Great.greatUniversalOnDrawing`](proof/Great/KernelTheorem.lean)**

```lean
theorem greatUniversalOnDrawing {n s t : Nat} (h : 5 ≤ n) (hs : s ≤ 4*n) (ht : t ≤ 4*n) :
    DrawnPlay (board n) (vacancy (board n) s) (peg t)
```

**[`Great.greatUniversal`](proof/Great/KernelTheorem.lean)**

```lean
theorem greatUniversal (n : Nat) (h : 5 ≤ n) : Universal (board n)
```

## Original question and sources

George I. Bell described the Great boards and conjectured universality for this range. This work supplies a constructive proof of his question.

- [George I. Bell, Great boards in peg solitaire](https://www.gibell.net/pegsolitaire/index.html#gridless)
- [Bell’s discussion of universality (2021 comments on The Breitenbach Singularity)](https://www.puzzlemad.co.uk/2021/05/the-brietenbach-singularity.html)

Run `python3 verify.py 02` from the collection root. See the [reproduction guide](../../REPRODUCE.md) for the toolchain and the [release record](../../RELEASE.md) for verification details.
