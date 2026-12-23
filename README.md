# Verified Math Notes

Seven results in combinatorics and recreational mathematics. Each title opens the theorem, PDF, proof files and original sources.

## Five principal results proved in Lean 4.37.1

- [The Carry-Symmetry Law for Digit-Reversing Multiplication](papers/01-carry-symmetry/README.md)  
  A palintiple has symmetric incoming carries exactly when its multiplier plus one divides the base ([Holt’s Conjecture 1](https://arxiv.org/abs/1410.2356v2)).
- [Universality of the Great Peg-Solitaire Boards](papers/02-great-boards/README.md)  
  On each of [Bell’s Great boards](https://www.gibell.net/pegsolitaire/index.html#gridless) with a center and at least 21 holes, any starting vacancy can lead to a single peg at any chosen hole.
- [Comparisons and Lucky Cars in Frustrated Parking Functions](papers/03-frustrated-parking/README.md)  
  Counts ascents, descents, plateaus and lucky cars jointly, answering [Question 4.2 of *Parking with Frustrated Drivers*](https://arxiv.org/abs/2609.35638v1).
- [When Carries of a Reverse Multiple Fail to Inherit Digit Reversal](papers/04-carry-inheritance/README.md)  
  In [derived palintiples](https://math.colgate.edu/~integers/q27/q27.pdf), carry inheritance can fail even when the upper multiplier equals the lower base. A finite-state test decides inheritance for fixed parameters.
- [The Length Spectrum of the Frogs’ Ring](papers/06-frogs-ring/README.md)  
  For [Dudeney’s twelve frogs (puzzle 48)](https://www.gutenberg.org/cache/epub/27635/pg27635-images.html), the possible solution lengths are exactly 118 plus any nonnegative multiple of 42.

## Two partially formalized notes

- [Scoring Bounds for Non-Wrapping Tchuka Ruma](notes/05-tchuka-ruma/README.md)  
  Confirms [Campbell and Chavey’s score ceilings](https://www.researchgate.net/publication/242324161_Tchuka_Ruma_Solitaire) across all board lengths for one to four seeds per pit. The fourth needs an external computation; their general Conjecture 5 remains open.
- [The Second-Largest Carpet in Dudeney’s Five Crescents of Byzantium](notes/07-five-crescents/README.md)  
  The runner-up in [puzzle 312](https://www.gutenberg.org/files/16713/16713-h/16713-h.htm) has area 29 in four symmetry classes. Lean checks the constructions; exact computation excludes all other contenders.

[Reproduce the checks](REPRODUCE.md) · [Results and theorem names (JSON)](results.json) · [How to cite](CITATION.md)

**Contributed by shad0wtime.** OpenAI assistants developed the mathematics and proofs under the contributor’s direction. The work has not been externally peer reviewed; verification does not establish historical priority.
