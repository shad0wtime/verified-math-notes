import Geometry
namespace Crescents
open Std Lean.Grind
set_option maxHeartbeats 3000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem cancel_den {d x y : R} (hd:0<d) (eq:d*x=d*y) : x=y := by
  have es := congrArg (fun z:R=>d⁻¹*z) eq
  have inv := Field.inv_mul_cancel (a:=d) (Preorder.ne_of_gt hd)
  change d⁻¹*(d*x)=d⁻¹*(d*y) at es
  simpa only [←Semiring.mul_assoc,inv,Semiring.one_mul] using es

/-- Open radial barycentric decomposition in an oriented nondegenerate triangle. -/
private theorem bary {ax ay bx by' X Y : R}
    (dpos : 0 < ax*by'-ay*bx) (ln : 0≤by'*X-bx*Y) (mn : 0≤ax*Y-ay*X)
    (inside : (by'*X-bx*Y)+(ax*Y-ay*X) < ax*by'-ay*bx) :
    ∃ l m:R, 0≤l ∧ 0≤m ∧ l+m<1 ∧ X=ax*l+bx*m ∧ Y=ay*l+by'*m := by
  let d := ax*by'-ay*bx
  let l := (by'*X-bx*Y)/d
  let m := (ax*Y-ay*X)/d
  have dd : 0<d := dpos
  have unit := Field.inv_mul_cancel (a:=d) (Preorder.ne_of_gt dd)
  have leq : l*d = by'*X-bx*Y := by dsimp only [l]; rw [Field.div_eq_mul_inv,Semiring.mul_assoc,unit,Semiring.mul_one]
  have meq : m*d = ax*Y-ay*X := by dsimp only [m]; rw [Field.div_eq_mul_inv,Semiring.mul_assoc,unit,Semiring.mul_one]
  have nn (t z:R) (e:t*d=z) (v:0≤z) : 0≤t := by
    apply Classical.byContradiction; intro w
    have w' : t<0 := by grind
    have := OrderedRing.mul_neg_of_neg_of_pos w' dd
    grind
  have lt1 : l+m<1 := by
    apply Classical.byContradiction; intro w
    have w' : 1≤l+m := by grind
    have z := OrderedRing.mul_le_mul_of_nonneg_right w' (Std.le_of_lt dd)
    change (by'*X-bx*Y)+(ax*Y-ay*X)<d at inside
    grind
  refine ⟨l,m,nn _ _ leq ln,nn _ _ meq mn,lt1,?_,?_⟩
  · apply cancel_den dd
    have u := congrArg (fun z:R => ax*z) leq
    have v := congrArg (fun z:R => bx*z) meq
    change (ax*by'-ay*bx)*X=d*(ax*l+bx*m)
    grind
  · apply cancel_den dd
    have u := congrArg (fun z:R => ay*z) leq
    have v := congrArg (fun z:R => by'*z) meq
    change (ax*by'-ay*bx)*Y=d*(ay*l+by'*m)
    grind

private theorem sector_signs (a b c d:R) :
    (0≤a ∧ b≤0) ∨ (0≤b ∧ c≤0) ∨ (0≤c ∧ d≤0) ∨ (0≤d ∧ -a≤0) ∨
    (0≤-a ∧ -b≤0) ∨ (0≤-b ∧ -c≤0) ∨ (0≤-c ∧ -d≤0) ∨ (0≤-d ∧ a≤0) := by grind (branches:=32)
/-- The full separating-axis equivalence for an arbitrary oriented carpet in the
normalized sector. If all signed separators fail, radial interpolation in the
Minkowski octagon gives an explicit point in *both* open interiors. -/
theorem separator_complete {p q h k x y : R} (pos:0<p) (q0:0≤q) (oq:q≤p)
    (disj : ¬ ∃ u v, CarpetInterior p q h k u v ∧ TileInterior x y u v) :
    Separator p q h k x y := by
  apply Classical.byContradiction; intro no
  let X := x-h; let Y := y-k
  have pr : 0 < p*p+q*q+2*p := by
    have := OrderedRing.sq_nonneg (a:=p); have := OrderedRing.sq_nonneg (a:=q); grind
  have bound : X < p+1 ∧ -X < p+1 ∧ Y < p+1 ∧ -Y < p+1 ∧
      (p-q)*X+(p+q)*Y < p*p+q*q+2*p ∧ -((p-q)*X+(p+q)*Y) < p*p+q*q+2*p ∧
      (p+q)*X-(p-q)*Y < p*p+q*q+2*p ∧ -((p+q)*X-(p-q)*Y) < p*p+q*q+2*p := by
    dsimp only [X,Y]; grind [Separator,NormalA,NormalB]
  have cs := sector_signs ((p+1)*Y-(q+1)*X) ((1-q)*Y-(p+1)*X) ((-q-1)*Y-(p+1)*X) ((-p-1)*Y-(1-q)*X)
  rcases cs with hc|hc|hc|hc|hc|hc|hc|hc
  · obtain ⟨l,m,hl,hm,lm,hx,hy⟩ := bary (ax:=(p+1)) (ay:=(q+1)) (bx:=(1-q)) (by':=(p+1)) (X:=X) (Y:=Y)
        (by grind) (by grind) (by grind) (by grind)
    change x-h=_ at hx; change y-k=_ at hy
    apply disj
    refine ⟨h+(p)*l+(-q)*m,k+(q)*l+(p)*m,?_,?_⟩
    · refine ⟨(1)*l+(1)*m,(1)*l+(-1)*m,?_⟩
      grind
    · unfold TileInterior; grind
  · obtain ⟨l,m,hl,hm,lm,hx,hy⟩ := bary (ax:=(1-q)) (ay:=(p+1)) (bx:=(-q-1)) (by':=(p+1)) (X:=X) (Y:=Y)
        (by grind) (by grind) (by grind) (by grind)
    change x-h=_ at hx; change y-k=_ at hy
    apply disj
    refine ⟨h+(-q)*l+(-q)*m,k+(p)*l+(p)*m,?_,?_⟩
    · refine ⟨(1)*l+(1)*m,(-1)*l+(-1)*m,?_⟩
      grind
    · unfold TileInterior; grind
  · obtain ⟨l,m,hl,hm,lm,hx,hy⟩ := bary (ax:=(-q-1)) (ay:=(p+1)) (bx:=(-p-1)) (by':=(1-q)) (X:=X) (Y:=Y)
        (by grind) (by grind) (by grind) (by grind)
    change x-h=_ at hx; change y-k=_ at hy
    apply disj
    refine ⟨h+(-q)*l+(-p)*m,k+(p)*l+(-q)*m,?_,?_⟩
    · refine ⟨(1)*l+(-1)*m,(-1)*l+(-1)*m,?_⟩
      grind
    · unfold TileInterior; grind
  · obtain ⟨l,m,hl,hm,lm,hx,hy⟩ := bary (ax:=(-p-1)) (ay:=(1-q)) (bx:=(-p-1)) (by':=(-q-1)) (X:=X) (Y:=Y)
        (by grind) (by grind) (by grind) (by grind)
    change x-h=_ at hx; change y-k=_ at hy
    apply disj
    refine ⟨h+(-p)*l+(-p)*m,k+(-q)*l+(-q)*m,?_,?_⟩
    · refine ⟨(-1)*l+(-1)*m,(-1)*l+(-1)*m,?_⟩
      grind
    · unfold TileInterior; grind
  · obtain ⟨l,m,hl,hm,lm,hx,hy⟩ := bary (ax:=(-p-1)) (ay:=(-q-1)) (bx:=(q-1)) (by':=(-p-1)) (X:=X) (Y:=Y)
        (by grind) (by grind) (by grind) (by grind)
    change x-h=_ at hx; change y-k=_ at hy
    apply disj
    refine ⟨h+(-p)*l+(q)*m,k+(-q)*l+(-p)*m,?_,?_⟩
    · refine ⟨(-1)*l+(-1)*m,(-1)*l+(1)*m,?_⟩
      grind
    · unfold TileInterior; grind
  · obtain ⟨l,m,hl,hm,lm,hx,hy⟩ := bary (ax:=(q-1)) (ay:=(-p-1)) (bx:=(q+1)) (by':=(-p-1)) (X:=X) (Y:=Y)
        (by grind) (by grind) (by grind) (by grind)
    change x-h=_ at hx; change y-k=_ at hy
    apply disj
    refine ⟨h+(q)*l+(q)*m,k+(-p)*l+(-p)*m,?_,?_⟩
    · refine ⟨(-1)*l+(-1)*m,(1)*l+(1)*m,?_⟩
      grind
    · unfold TileInterior; grind
  · obtain ⟨l,m,hl,hm,lm,hx,hy⟩ := bary (ax:=(q+1)) (ay:=(-p-1)) (bx:=(p+1)) (by':=(q-1)) (X:=X) (Y:=Y)
        (by grind) (by grind) (by grind) (by grind)
    change x-h=_ at hx; change y-k=_ at hy
    apply disj
    refine ⟨h+(q)*l+(p)*m,k+(-p)*l+(q)*m,?_,?_⟩
    · refine ⟨(-1)*l+(1)*m,(1)*l+(1)*m,?_⟩
      grind
    · unfold TileInterior; grind
  · obtain ⟨l,m,hl,hm,lm,hx,hy⟩ := bary (ax:=(p+1)) (ay:=(q-1)) (bx:=(p+1)) (by':=(q+1)) (X:=X) (Y:=Y)
        (by grind) (by grind) (by grind) (by grind)
    change x-h=_ at hx; change y-k=_ at hy
    apply disj
    refine ⟨h+(p)*l+(p)*m,k+(q)*l+(q)*m,?_,?_⟩
    · refine ⟨(1)*l+(1)*m,(1)*l+(1)*m,?_⟩
      grind
    · unfold TileInterior; grind
theorem separator_iff {p q h k x y:R} (hp:0<p) (q0:0≤q) (oq:q≤p) :
    Separator p q h k x y ↔ ¬ ∃ u v, CarpetInterior p q h k u v ∧ TileInterior x y u v :=
  ⟨separator_sound oq q0 hp,separator_complete hp q0 oq⟩
#print axioms separator_iff
end Crescents
