# Comparisons and Lucky Cars in Frustrated Parking Functions

**Contributed by shad0wtime.** OpenAI assistants developed and drafted the mathematics and its formalizations under the contributor’s direction. This credit is not a claim of personal proof authorship or independent human review.

**Status:** main result fully formalized in Lean 4.37.1.  
[Read the paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean entry point](proof/Compact.lean) · [Collection](../../README.md)

## Abstract

Which drivers get the spaces they wanted, and where do consecutive preferences rise, tie, or fall? The count keeps both kinds of information rather than treating them independently. A binomial product counts required rises, ties and lucky cars in the original preference word, summed over initially occupied layouts. A transfer formula handles exact comparison and luck patterns.

## Result

Group consecutive equal preferences; inside each block, require a rise from one group to the next. Leave comparisons between blocks free. For block i let ℓᵢ be its size in cars, kᵢ its number of groups and sᵢ the number of group leaders required to be lucky. Set D = Σᵢ(ℓᵢ + kᵢ − sᵢ) and let Tᵢ be the same sum restricted to blocks j > i. For h initially occupied spots, summing over all initial layouts, the number of successful layout/word pairs is binom(D + h, h) × ∏ᵢ binom(Tᵢ + kᵢ, kᵢ). A tie follower cannot be lucky.

## What Lean checks

Lean proves the product from the literal car-by-car parking rule and gives a separate exact transfer expression for any rise/tie/fall and lucky/unlucky/free tests. The PDF also gives an inclusion–exclusion derivation, sampling and thinning results, and a stability result; the sampling, thinning and stability conclusions are not claimed to be Lean-certified.

**[`FrustratedParking.Compact.original_binomial_product`](proof/Compact.lean)**

```lean
theorem original_binomial_product (shapes : List (List Group)) (h : Nat)
    (nonempty : ∀ g ∈ shapes, g ≠ []) :
    original (carCount shapes) h (requirements (gapAt (rows shapes)) (luckAt (rows shapes))) =
      binom (dim (specBlocks shapes)+h) h * binomialFactors (specBlocks shapes)
```

**[`FrustratedParking.original_joint_law`](proof/Parking.lean)**

```lean
theorem original_joint_law (n h : Nat) (gaps : Nat → Option Sign) (lucky : Nat → Option Bool) :
    original n h (requirements gaps lucky) = orderFormula n h (requirements gaps lucky)
```

## Original question and sources

Joshua Hallam, Jenson Molebash and Chris Porter asked for the comparison distribution in Question 4.2 of their preprint. Their existing lucky-car counts are not claimed here as new. The authors cite student theses; the Porter thesis was not available for the earlier priority check.

- [Hallam, Molebash & Porter, Parking with Frustrated Drivers, Question 4.2 (2026)](https://arxiv.org/abs/2609.35638v1)
- [Jenson Molebash, Parking Lot Functions (2026)](https://digitalcommons.lmu.edu/math_thesis/3/)

Run `python3 verify.py 03` from the collection root. See the [reproduction guide](../../REPRODUCE.md) for the toolchain and the [release record](../../RELEASE.md) for verification details.
