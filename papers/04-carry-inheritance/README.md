# When Carries of a Reverse Multiple Fail to Inherit Digit Reversal

**Contributed by shad0wtime.** OpenAI assistants developed and drafted the mathematics and its formalizations under the contributor’s direction. This credit is not a claim of personal proof authorship or independent human review.

**Status:** main result fully formalized in Lean 4.37.1.  
[Read the paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean entry point](proof/CarryInheritance.lean) · [Collection](../../README.md)

## Abstract

In one family, one carry word is itself a reverse multiple and a second one is not, even if the lower multiplier can be chosen freely. The contrast persists in infinitely many bases. The upper multiplier equaling the lower base does not force every carry word to inherit digit reversal; a finite-state test decides inheritance for fixed parameters at all lengths.

## Result

For every integer t ≥ 0 take upper base G = 25,846,085 + 22,857,960t and upper multiplier 4781. There are two genuine reverse multiples, one with four digits and one with seventeen. In base 4781 the first internal carry word is 577 times its reversal. No allowed lower multiplier works for the second carry word.

## What Lean checks

For admissible fixed upper and lower parameters, the formal development also decides whether some member inherits and whether every member inherits. The bound 1 + k²(m² + 1) is on recognition states (upper multiplier k, lower multiplier m), not on digit length. The formalization derives actual carries from positional numerals.

**[`CarryInheritance.counterexample_in_every_lifted_base`](proof/CarryInheritance.lean)**

```lean
theorem counterexample_in_every_lifted_base (t : Nat) :
    let G : Int := 25846085 + 22857960*(t : Int)
    ∃ a b : Int → Int,
      Palintiple 4 4781 G a ∧ Palintiple 17 4781 G b ∧
      carryWord 4 4781 G a = U ∧ carryWord 17 4781 G b = V ∧
      Inherits 4 4781 G a 577 4781 ∧
      ∀ m : Int, ¬ Inherits 17 4781 G b m 4781
```

**[`CarryInheritance.Recognition.everyInheritsDecider`](proof/FamilyDecision.lean)**

```lean
def everyInheritsDecider {k G m b : Nat} (hk : 2≤k) (hG : k<G) (hm : 2≤m) (hb : m<b) :
    Decidable (∀ (L : Nat) (a : Int → Int), Palintiple L k G a → Inherits L k G a m b)
```

**[`CarryInheritance.Recognition.someInheritsDecider`](proof/FamilyDecision.lean)**

```lean
def someInheritsDecider {k G m b : Nat} (hk : 2≤k) (hG : k<G) (hm : 2≤m) (hb : m<b) :
    Decidable (∃ (L : Nat) (a : Int → Int), Palintiple L k G a ∧ Inherits L k G a m b)
```

## Original question and sources

The example answers a family-inheritance question in §7.1 of Benjamin V. Holt’s Derived Palintiple Families and Their Palinomials.

- [Holt, Derived Palintiple Families and Their Palinomials, §7.1 (Integers, 2016)](https://math.colgate.edu/~integers/q27/q27.pdf)

Run `python3 verify.py 04` from the collection root. See the [reproduction guide](../../REPRODUCE.md) for the toolchain and the [release record](../../RELEASE.md) for verification details.
