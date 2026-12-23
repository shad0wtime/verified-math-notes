import Automaton

namespace CarryInheritance.Recognition
open SymmetricCarries

theorem pal_congr {L : Nat} {m b : Int} {d e : Int → Int}
    (h : ∀ j, 0≤j → j<(L : Int) → d j=e j) :
    Palintiple L m b d ↔ Palintiple L m b e := by
  have conv {a a' : Int → Int} (eq : ∀ j, 0≤j → j<(L:Int) → a j=a' j)
      (P : Palintiple L m b a) : Palintiple L m b a' := by
    have C := reversal_product_gives_columns P.1 P.2
    have s := seg_congr (by omega) (seg_of_columns C) eq (fun _ _ _ => rfl)
    have hn := C.length_ge
    apply pal_of_columns (columns_of_seg hn C.multiplier_ge C.multiplier_lt_base _ _ s)
    · rw [←eq 0 (by omega) (by omega)]; exact C.units_pos
    · rw [←eq ((L:Int)-1) (by omega) (by omega)]; exact C.leading_pos
  exact ⟨conv h,conv (fun j i n => (h j i n).symm)⟩

@[simp] theorem inside_len (L : Nat) (c : Int → Int) : (inside L c).length = L-1 := by
  simp [inside]

/-- For every in-range units-first digit of the MSB-first internal-carry
list, list lookup really returns ordinary carry number j+1. -/
theorem digit_inside (L : Nat) (c : Int → Int) (j : Int) (j0 : 0≤j) (jn : j<(L-1 : Nat)) :
    listDigit (inside L c) j=c (j+1) := by
  unfold listDigit
  have ok : j.toNat < (inside L c).reverse.length := by simp; omega
  rw [List.getElem?_eq_getElem ok, List.getElem_reverse]
  simp only [Option.getD_some,inside,List.length_ofFn,List.getElem_ofFn]
  congr 1
  omega

theorem lower_root_iff {m b : Nat} {w : Word} (hm : 2≤m) (hb : m<b) :
    Lower m b true 0 0 w ↔ Palintiple w.len m b w.atD := by
  constructor
  · rintro ⟨c,s,f⟩
    obtain ⟨nz,h,l⟩ := f rfl
    have long : 2≤w.len := by
      by_cases hh : w.len=1
      · have eq := s.col 0 (by omega) (by omega)
        rw [show (w.len:Int)-1-0=0 by omega,s.first,
            show (0:Int)+1=w.len by omega,s.last] at eq
        simp only [Int.add_zero,Int.mul_zero] at eq
        exact False.elim (one_digit_impossible (w.atD 0) m l (by omega) eq)
      · omega
    exact pal_of_columns (columns_of_seg (by omega) (by omega) (by omega) l h s)
  · intro P
    have C := reversal_product_gives_columns P.1 P.2
    exact ⟨_,seg_of_columns C,fun _ => ⟨by have := C.length_ge; omega,C.leading_pos,C.units_pos⟩⟩

theorem upper_root_iff {k G : Nat} {w : Word} (hk : 2≤k) (hG : k<G) :
    Upper k G true 0 0 w ↔
      ∃ d, Palintiple (w.len+1) k G d ∧
        ∀ (j:Int), 0≤j → j<w.len → canonicalCarries (w.len+1) k G d (j+1)=w.atD j := by
  constructor
  · rintro ⟨d,s,fp⟩
    obtain ⟨nz,dt,d0⟩ := fp rfl
    have dn : 0<d ((w.len:Int)+1-1) := by simpa using dt
    have C := columns_of_seg (by omega) (by omega : (2:Int)≤k) (by omega : (k:Int)<G) d0 dn s
    refine ⟨d,pal_of_columns (L:=w.len+1) C,?_⟩
    intro j j0 jN
    exact (columns_are_canonical (L:=w.len+1) C _ (by omega) (by omega)).trans (extend_in j0 jN)
  · rintro ⟨d,P,eq⟩
    have h := reversal_product_gives_columns P.1 P.2
    have long := h.length_ge
    let c := canonicalCarries (w.len+1) k G d
    have cg (j : Int) (j0 : 0≤j) (jN : j≤(w.len:Int)+1) :
        c j=extend w.len 0 0 w.atD j := by
      by_cases l : j=0
      · simpa [l,c] using h.first_zero
      by_cases t : j=(w.len:Int)+1
      · simpa [t,c,extend_top (show (0:Int)≤w.len by omega)] using h.final_zero
      have i0 : 0≤j-1 := by omega
      have iN : j-1<(w.len:Int) := by omega
      have a := eq _ i0 iN
      have b := extend_in (H:=0) (L:=0) (f:=w.atD) i0 iN
      rw [show j-1+1=j by omega] at a b
      exact a.trans b.symm
    refine ⟨d,seg_congr (by omega) (seg_of_columns h) (fun _ _ _ => rfl) cg,?_⟩
    intro _
    exact ⟨by omega,by simpa using h.leading_pos,h.units_pos⟩

theorem inherits_as_word {k G m b : Int} {L : Nat} {a : Int → Int} {w : Word}
    (len : w.len=L-1)
    (sync : ∀ (j:Int), 0≤j → j<w.len → canonicalCarries L k G a (j+1)=w.atD j) :
    Inherits L k G a m b ↔ Palintiple w.len m b w.atD := by
  unfold Inherits WordPal carryWord
  rw [inside_len,←len]
  apply pal_congr
  intro j j0 jN
  exact (digit_inside _ _ _ j0 (by omega)).trans (sync j j0 jN)

/-- Semantic bridge at the distinguished initial state. The family
quantifies over every length and every ordinary positional numeral; we do
not define the family to mean only the accepted graph language. -/
theorem actual_family_iff {k G m b : Nat} (hk : 2≤k) (hG : k<G)
    (hm : 2≤m) (hb : m<b) (pol : Bool) :
    (∃ w, Result G b pol (none : S k m) w) ↔
    ∃ (L : Nat) (a : Int → Int), Palintiple L k G a ∧ chosen pol (Inherits L k G a m b) := by
  constructor
  · rintro ⟨w,U,D⟩
    change Upper k G true 0 0 w at U
    change chosen pol (Lower m b true 0 0 w) at D
    obtain ⟨a,hu,sync⟩ := (upper_root_iff hk hG).mp U
    have hlen : w.len=w.len+1-1 := by omega
    have chain := (lower_root_iff (w:=w) hm hb).trans ((inherits_as_word hlen sync).symm)
    exact ⟨w.len+1,a,hu,(chosen_congr pol chain).mp D⟩
  · rintro ⟨L,a,hu,D⟩
    have len := hu.1.length_ge
    let w := makeWord (L-1) (fun j => canonicalCarries L k G a (j+1))
    have wl : w.len=L-1 := make_len _ _
    have wl' : w.len+1=L := by omega
    have sync (j : Int) (j0 : 0≤j) (jn : j<w.len) :
        canonicalCarries L k G a (j+1)=w.atD j :=
      (make_at (L-1) (fun i => canonicalCarries L k G a (i+1)) _ j0 (by omega)).symm
    have U : Upper k G true 0 0 w := by
      apply (upper_root_iff hk hG).mpr
      rw [wl']
      exact ⟨a,hu,sync⟩
    have chain := (inherits_as_word (m:=(m:Int)) (b:=(b:Int)) wl sync).trans ((lower_root_iff hm hb).symm)
    exact ⟨w,U,(chosen_congr pol chain).mp D⟩

end CarryInheritance.Recognition
