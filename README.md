# Verified Math Notes

Four times 2178 is 8712. The carries **entering** those four columns are 0, 3, 3, 0. Is it an accident that they read the same backwards? [Paper 01](papers/01-carry-symmetry/paper.pdf) gives an exact test in every base and credits the conjecture to Benjamin V. Holt.

This collection contains **five papers whose principal results are proved in Lean 4.37.1**, followed by **two notes with partial formalizations**. Each entry links the actual manuscript, editable TeX, a Lean entry point, and the source of the original problem. The notes do not substitute an ordinary program run for a formal proof.

[Machine-readable results](results.json) · [How to reproduce the checks](REPRODUCE.md) · [All runnable proof sources in one ZIP](downloads/proof-sources.zip) · [Version and verification record](RELEASE.md)

## Five papers with Lean-checked principal results

**[01 · The Carry-Symmetry Law for Digit-Reversing Multiplication](papers/01-carry-symmetry/paper.pdf)**  
An existing positive base-b reverse multiple with multiplier m has symmetric incoming carries exactly when m + 1 divides b.  
[Abstract and theorem](papers/01-carry-symmetry/README.md) · [LaTeX](papers/01-carry-symmetry/paper.tex) · [Lean source](papers/01-carry-symmetry/proof/PositionalNumerals.lean) · [Primary reference](https://arxiv.org/abs/1410.2356v2)

**[02 · Universality of the Great Peg-Solitaire Boards](papers/02-great-boards/paper.pdf)**  
Every centered Great board with n ≥ 5 rings (4n + 1 holes) permits every ordered pair of starting vacancy and final peg.  
[Abstract and theorem](papers/02-great-boards/README.md) · [LaTeX](papers/02-great-boards/paper.tex) · [Lean source](papers/02-great-boards/proof/Great/KernelTheorem.lean) · [Primary reference](https://www.gibell.net/pegsolitaire/index.html#gridless)

**[03 · Comparisons and Lucky Cars in Frustrated Parking Functions](papers/03-frustrated-parking/paper.pdf)**  
A binomial product counts required rises, ties and lucky cars in the original preference word, summed over initially occupied layouts. A transfer formula handles exact comparison and luck patterns.  
[Abstract and theorem](papers/03-frustrated-parking/README.md) · [LaTeX](papers/03-frustrated-parking/paper.tex) · [Lean source](papers/03-frustrated-parking/proof/Compact.lean) · [Primary reference](https://arxiv.org/abs/2609.35638v1)

**[04 · When Carries of a Reverse Multiple Fail to Inherit Digit Reversal](papers/04-carry-inheritance/paper.pdf)**  
The upper multiplier equaling the lower base does not force every carry word to inherit digit reversal; a finite-state test decides inheritance for fixed parameters at all lengths.  
[Abstract and theorem](papers/04-carry-inheritance/README.md) · [LaTeX](papers/04-carry-inheritance/paper.tex) · [Lean source](papers/04-carry-inheritance/proof/AllResults.lean) · [Primary reference](https://math.colgate.edu/~integers/q27/q27.pdf)

**[06 · The Length Spectrum of the Frogs’ Ring](papers/06-frogs-ring/paper.pdf)**  
For Dudeney’s 12 frogs the exact length set is 118 + 42h for integers h ≥ 0; the paper also classifies balanced, near-balanced and singleton-opponent populations.  
[Abstract and theorem](papers/06-frogs-ring/README.md) · [LaTeX](papers/06-frogs-ring/paper.tex) · [Lean source](papers/06-frogs-ring/proof/FrogsRing.lean) · [Primary reference](https://www.gutenberg.org/cache/epub/27635/pg27635-images.html)

The formal claims have boundaries: paper 01’s separate highest-carry reformulation is written-only; paper 02’s all-size result is for the centered boards, not its general centerless-annulus corollary; paper 03’s sampling, thinning and stability extensions are written proofs. Paper 06 does not classify all unequal populations.

## Two notes with partial formalizations

**[05 · Scoring Bounds for Non-Wrapping Tchuka Ruma](notes/05-tchuka-ruma/paper.pdf)**  
For k = 1, 2, 3 the all-length maxima 7, 15, 13 first occur at 11, 20, 24 pits; Lean checks all three profiles. The four-seed result (26 at 35 pits) has mixed evidence.  
[Abstract and theorem](notes/05-tchuka-ruma/README.md) · [LaTeX](notes/05-tchuka-ruma/paper.tex) · [Lean source](notes/05-tchuka-ruma/proof/profiles/Profile3.lean) · [Primary reference](https://www.researchgate.net/publication/242324161_Tchuka_Ruma_Solitaire)

**[07 · The Second-Largest Carpet in Dudeney’s Five Crescents of Byzantium](notes/07-five-crescents/paper.pdf)**  
The runner-up area is 29 across four symmetry classes (32 labeled layouts). Lean certifies constructions and the fixed-orientation theorem; global exclusions use exact arithmetic outside Lean.  
[Abstract and theorem](notes/07-five-crescents/README.md) · [LaTeX](notes/07-five-crescents/paper.tex) · [Lean source](notes/07-five-crescents/proof/Main.lean) · [Primary reference](https://www.gutenberg.org/files/16713/16713-h/16713-h.htm)

In note 05, four-seed coverage and the first attaining length use an independent program; the general finite bounded-descents theorem is written-only. In note 07, the exact all-angle census and the winner’s global upper bound are independently computed, not unconditional Lean theorems.

## Original problems and alternate names

- **Digit reversal:** Benjamin V. Holt’s symmetric-palintiple Conjecture 1; the 1089 Young graph; derived palintiples and carry inheritance (§7.1).
- **Combinatorics:** Hallam–Molebash–Porter, *Parking with Frustrated Drivers*, Question 4.2: ascents, descents, plateaus and lucky cars. George I. Bell’s Great 21 is the smallest board in the centered single-vacancy/single-survivor theorem.
- **Recreational mathematics:** Henry E. Dudeney’s *Canterbury Puzzles* 48 (Frogs’ Ring) and *Amusements in Mathematics* 312 (Five Crescents of Byzantium); Campbell–Chavey’s Tchuka Ruma solitaire. Their unrestricted Conjecture 5 is **not** resolved here.

## Reproduce one result

After installing [the pinned Lean toolchain](https://github.com/leanprover/lean4/releases/tag/v4.37.1), run this from the collection root with Python 3 and Bash:

```sh
python3 verify.py 01
```

For the lead paper this rebuilds two modules, exports fourteen theorem declarations and rechecks their dependency closure. A successful independent proof-object replay prints `checked 3513 declarations`. Run `python3 verify.py integrity` for a quick byte check without Lean. The [reproduction guide](REPRODUCE.md) explains the other targets and the difference between checks.

## Provenance and citation

**Contributed by shad0wtime.** OpenAI assistants developed and drafted the mathematics and its formalizations under the contributor’s direction. This credit is not a claim of personal proof authorship or independent human review.

The named historical authors are cited for their problems and earlier results; they are not coauthors of these notes. Mechanical checks are not external human peer review and do not establish historical priority. Cite the individual paper by title and version; see [citation](CITATION.md) and [rights and third-party material](RIGHTS.md). This collection has no assigned DOI.

**Citation:** *Verified Math Notes*. Contributed by shad0wtime, collection v1.0.0. [Repository](https://github.com/shad0wtime/verified-math-notes) · [CITATION.cff](CITATION.cff). For a particular result, include the manuscript title and commit or release.

The optional offline reader needs no build or server: open `index.html` from the extracted **full** collection. On a repository host, use the PDF and Lean links above directly.
