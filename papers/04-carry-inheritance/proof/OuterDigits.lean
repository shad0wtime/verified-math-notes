import CarryInheritance

namespace CarryInheritance
open SymmetricCarries

/-- The units congruence with its actual quotient and the leading-column
inequality for any genuine reverse multiple. -/
theorem outer_columns {L : Nat} {m b : Int} {d : Int → Int}
    (pal : Palintiple L m b d) :
    (∃ u : Int, m*d ((L:Int)-1)=d 0+b*u) ∧
    0 ≤ d ((L:Int)-1)-m*d 0 ∧ d ((L:Int)-1)-m*d 0 ≤ m-1 := by
  have C := reversal_product_gives_columns pal.1 pal.2
  have n := C.length_ge
  let c := canonicalCarries L m b d
  have ucol := C.column 0 (by omega) (by omega)
  have tcol := C.column ((L:Int)-1) (by omega) (by omega)
  rw [show (L:Int)-1-((L:Int)-1)=0 by omega,show (L:Int)-1+1=L by omega,C.final_zero] at tcol
  have cs := C.carries ((L:Int)-1) (by omega) (by omega)
  simp only [Int.mul_zero,Int.add_zero] at tcol
  refine ⟨⟨c 1,?_⟩,by omega⟩
  simpa [C.first_zero,c] using ucol

/-- Only one multiplier can satisfy the two outside columns for fixed
outside digits. Multiplying the two units equations across eliminates p
and shows that b divides (n-m)q; that nonzero multiple would be too small. -/
theorem same_ends_force_same_multiplier {m n b p q : Int}
    (hm : 0<m) (hn : 0<n) (qp : 0<q) (pb : p<b)
    (um : ∃ r : Int, m*p=q+b*r) (un : ∃ r : Int, n*p=q+b*r)
    (tm : m*q ≤ p) (tn : n*q ≤ p) : m=n := by
  have no {i j : Int} (ip : 0<i) (ij : i<j) (tj : j*q≤p)
      (u : ∃ x : Int,i*p=q+b*x) (v : ∃ y : Int,j*p=q+b*y) : False := by
    obtain ⟨x,ex⟩ := u
    obtain ⟨y,ey⟩ := v
    have e₁ := congrArg (fun z : Int => j*z) ex
    have e₂ := congrArg (fun z : Int => i*z) ey
    have e : (j-i)*q=b*(i*y-j*x) := by grind
    have pos := Int.mul_pos (show 0<j-i by omega) qp
    have iq := Int.mul_pos ip qp
    have top : (j-i)*q<b := by grind
    have bp : 0<b := by omega
    by_cases z : 0<i*y-j*x
    · have big := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤i*y-j*x by omega)
          (show 0≤b by omega)
      simp only [Int.mul_one] at big
      omega
    · have sm := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤b by omega)
          (show i*y-j*x≤0 by omega)
      omega
  by_cases e : m=n
  · exact e
  by_cases h : m<n
  · exact False.elim (no hm h tn um un)
  · exact False.elim (no hn (by omega : n<m) tm un um)

/-- Same base + same nonzero outside digits leave at most one multiplier;
the middle digits and even the two lengths may differ. -/
theorem numerals_same_ends_same_multiplier {L M : Nat} {m n b : Int} {d e : Int → Int}
    (P : Palintiple L m b d) (R : Palintiple M n b e)
    (outsideHigh : d ((L:Int)-1)=e ((M:Int)-1)) (outsideLow : d 0=e 0) : m=n := by
  obtain ⟨u,top,_⟩ := outer_columns P
  obtain ⟨v,top',_⟩ := outer_columns R
  have hm := P.1.multiplier_ge
  have hn := R.1.multiplier_ge
  have len := P.1.length_ge
  have bound := (P.1.digit ((L:Int)-1) (by omega) (by omega)).2
  rw [←outsideHigh,←outsideLow] at v top'
  exact same_ends_force_same_multiplier (by omega) (by omega) P.1.units_pos bound u v (by omega) (by omega)

#print axioms outer_columns
#print axioms same_ends_force_same_multiplier
#print axioms numerals_same_ends_same_multiplier
end CarryInheritance
