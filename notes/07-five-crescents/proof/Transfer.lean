import Arrangement
namespace Crescents
open Std Lean.Grind
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Semiring.natCast Ring.intCast
def plusL (i : Nat) (n : LL) : LL := ⟨n.a,n.b,n.a*xi i+n.b*yi i+n.z⟩
def minusL (i : Nat) (n : LL) : LL := ⟨n.a,n.b,n.a*xi i+n.b*yi i-n.z⟩
theorem mem_tile_lines {i : Nat} {n : LL} (hi : i<64) (hn : n∈normals) : plusL i n ∈ raw ∧ minusL i n ∈ raw := by
  constructor <;> apply List.mem_eraseDups.mpr <;> apply List.mem_append.mpr <;> right <;>
    apply List.mem_flatMap.mpr <;> refine ⟨i,List.mem_range.mpr hi,?_⟩ <;>
    apply List.mem_flatMap.mpr <;> exact ⟨n,hn,by simp [plusL,minusL]⟩

def passing (n : LL) (x y H K : R) :=
  let t := (n.a:R)*(x-H)+(n.b:R)*(y-K)
  (n.z:R) ≤ t ∨ (n.z:R) ≤ -t

theorem passes_iff {h k x y : R} :
    Separator 7 3 h k x y ↔ ∃ n ∈ normals, passing n x y h k := by
  simp [normals,passing]
  grind [Separator,NormalA,NormalB]

theorem tcx (i : Nat) : (tileX i : R)=(xi i:R) := by
  simp only [xi,tileX,Ring.intCast_sub,Ring.intCast_mul,Ring.intCast_natCast]; grind
theorem tcy (i : Nat) : (tileY i : R)=(yi i:R) := by
  simp only [yi,tileY,Ring.intCast_sub,Ring.intCast_mul,Ring.intCast_natCast]; grind

theorem preserve_sep {h k H K : R} {i : Nat} (hi : i<64) (E : Extends h k H K)
    (s : Separator 7 3 h k (tileX i) (tileY i)) :
    Separator 7 3 H K (tileX i) (tileY i) := by
  obtain ⟨n,hn,v⟩ := passes_iff.mp s
  apply passes_iff.mpr
  refine ⟨n,hn,?_⟩
  have m := mem_tile_lines hi hn
  have low := (E _ m.2).1
  have high := (E _ m.1).2
  simp only [minusL,plusL,val,Ring.intCast_add,Ring.intCast_sub,Ring.intCast_mul] at low high
  rw [tcx,tcy] at v ⊢
  grind [passing]

theorem passes_integer {v : Vtx} (hv : v∈listed) {h k : R} (pt : Realizes v h k) {i : Nat}
    (s : Separator 7 3 h k (tileX i) (tileY i)) : permitted v i=true := by
  obtain ⟨n,hn,pass⟩ := passes_iff.mp s
  apply List.any_eq_true.mpr
  refine ⟨n,hn,?_⟩
  have pd : 0<v.d := of_decide_eq_true (List.all_eq_true.mp pos_table v hv)
  have pw : 0≤n.z := by
    simp only [normals,List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl <;> decide
  let b : Int := n.a*(v.d*xi i-v.h)+n.b*(v.d*yi i-v.k)
  have ez := pt.1; have ek := pt.2
  have ex := congrArg (fun w:R => (n.a:R)*w) ez
  have ey := congrArg (fun w:R => (n.b:R)*w) ek
  have hb : (b:R) = (v.d:R)*((n.a:R)*((xi i:R)-h)+(n.b:R)*((yi i:R)-k)) := by
    simp only [b,Ring.intCast_add,Ring.intCast_sub,Ring.intCast_mul]
    grind
  have cp := Std.le_of_lt (OrderedRing.pos_intCast_of_pos (R:=R) _ pd)
  have dw : 0 ≤ n.z*v.d := Int.mul_nonneg pw (by omega)
  have nor : n.z*v.d ≤ b ∨ n.z*v.d ≤ -b := by
    rw [tcx,tcy] at pass
    rcases pass with g|g
    · left; apply OrderedRing.le_of_intCast_le_intCast (R:=R)
      have := OrderedRing.mul_le_mul_of_nonneg_left g cp
      rw [Ring.intCast_mul,hb]; grind
    · right; apply OrderedRing.le_of_intCast_le_intCast (R:=R)
      have := OrderedRing.mul_le_mul_of_nonneg_left g cp
      rw [Ring.intCast_mul,Ring.intCast_neg,hb]; grind
  apply _root_.decide_eq_true
  change (n.z*v.d).natAbs ≤ b.natAbs
  omega

theorem fits_centre {Q : Layout} {h k : R} (fit : CarpetFits Q 7 3 h k) :
    (-1≤h ∧ h≤1) ∧ (-1≤k ∧ k≤1) := by
  have a := fit.1 (h+7) (k+3) ⟨1,1,by grind⟩
  have b := fit.1 (h-7) (k-3) ⟨-1,-1,by grind⟩
  have c := fit.1 (h-3) (k+7) ⟨1,-1,by grind⟩
  have d := fit.1 (h+3) (k-7) ⟨-1,1,by grind⟩
  grind

theorem fixed_to_finite {Q : Layout} {h k : R} (board : Q.Sublist (List.range 64)) (fit : CarpetFits Q 7 3 h k) :
    ∃ v ∈ listed, ∀ i ∈ Q, permitted v i=true := by
  obtain ⟨x0,y0⟩ := fits_centre fit
  obtain ⟨H,K,xb,yb,extd,l,hl,m,hm,di,e1,e2⟩ := move_to_corner x0 y0
  obtain ⟨v,hv,pt⟩ := corner_is_listed xb yb hl hm di e1 e2
  exact ⟨v,hv,fun i hi => passes_integer hv pt (preserve_sep (List.mem_range.mp (board.subset hi)) extd (fixed_complete (fit.2 i hi)))⟩
#print axioms fixed_to_finite
end Crescents
