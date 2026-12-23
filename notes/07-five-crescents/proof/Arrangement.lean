import Fixed
namespace Crescents
open Std Lean.Grind
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
deriving instance ReflBEq for LL, Vtx
deriving instance LawfulBEq for LL, Vtx

def raw := allLines.eraseDups
def det (l m : LL) := l.a*m.b-l.b*m.a
def hnum (l m : LL) := l.z*m.b-l.b*m.z
def knum (l m : LL) := l.a*m.z-l.z*m.a
def sg (l m : LL) : Int := if det l m < 0 then -1 else 1
def den (l m : LL) := sg l m * det l m
def nh (l m : LL) := sg l m * hnum l m
def nk (l m : LL) := sg l m * knum l m

def PairCert (l m : LL) : Prop :=
  det l m=0 ∨ (0<den l m ∧ (nh l m < -den l m ∨ den l m < nh l m ∨
    nk l m < -den l m ∨ den l m < nk l m ∨
    ∃ v ∈ listed, den l m*v.h = nh l m*v.d ∧ den l m*v.k = nk l m*v.d))
def PairB (l m : LL) : Bool :=
  det l m==0 || (0<den l m && (nh l m < -den l m || den l m < nh l m ||
    nk l m < -den l m || den l m < nk l m ||
    listed.any (fun v => den l m*v.h == nh l m*v.d && den l m*v.k == nk l m*v.d)))
theorem pair_spec {l m : LL} : PairB l m=true ↔ PairCert l m := by simp [PairB,PairCert,List.any_eq_true,_root_.or_assoc]
def small : List LL := [⟨0,1,-1⟩,⟨0,1,1⟩,⟨1,0,-1⟩,⟨1,0,1⟩,⟨2,5,-7⟩,⟨2,5,-5⟩,⟨2,5,-3⟩,⟨2,5,-1⟩,⟨2,5,1⟩,⟨2,5,3⟩,⟨2,5,5⟩,⟨2,5,7⟩,⟨5,-2,-7⟩,⟨5,-2,-5⟩,⟨5,-2,-3⟩,⟨5,-2,-1⟩,⟨5,-2,1⟩,⟨5,-2,3⟩,⟨5,-2,5⟩,⟨5,-2,7⟩]
def ab (x : Int) := (Int.ofNat x.natAbs)
def boundLine (l : LL) : Bool := small.contains l || l.z < -(ab l.a+ab l.b) || ab l.a+ab l.b < l.z
theorem line_table : (allLines.all boundLine)=true := by decide +kernel
theorem raw_table : (small.all (fun l=>small.all (PairB l)))=true := by decide +kernel
theorem pos_table : (listed.all (fun v=>decide (0<v.d)))=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Semiring.natCast Ring.intCast

def PLine (l : LL) : Halfplane R := ⟨l.a,l.b,l.z⟩
def NLine (l : LL) : Halfplane R := ⟨-(l.a:R),-(l.b:R),-(l.z:R)⟩
def val (l : LL) (H K : R) := (l.a:R)*H+(l.b:R)*K
def Extends (h k H K : R) := ∀ l ∈ raw,
   (val l h k ≤ (l.z:R) → val l H K ≤ (l.z:R)) ∧
   ((l.z:R) ≤ val l h k → (l.z:R) ≤ val l H K)

private theorem cast_lt {a b : Int} (h : a<b) : (a:R)<(b:R) := by
  have v : 0 < b-a := by omega
  have w := OrderedRing.pos_intCast_of_pos (R := R) _ v
  rw [Ring.intCast_sub] at w
  grind

theorem mem_raw_bounds {l:LL} (h : l ∈ bounds) : l ∈ raw :=
  List.mem_eraseDups.mpr (List.mem_append_left _ h)

private theorem neg_line_rev {l : LL} {x y : R} (w : (NLine l).atPt x y ≤ (NLine (R:=R) l).c) : (l.z:R) ≤ val l x y := by
  change -(l.a:R)*x + -(l.b:R)*y ≤ -(l.z:R) at w
  change (l.z:R) ≤ (l.a:R)*x+(l.b:R)*y
  grind
private theorem neg_line_fwd {l : LL} {x y : R} (w : (l.z:R) ≤ val l x y) : (NLine l).atPt x y ≤ (NLine (R:=R) l).c := by
  change -(l.a:R)*x + -(l.b:R)*y ≤ -(l.z:R)
  change (l.z:R) ≤ (l.a:R)*x+(l.b:R)*y at w
  grind
/-- Keep every signed line containing the given centre in its closed halfplane.
Moving to a vertex of their common cell preserves all *weak*, not just strict,
tests; this covers centres lying on an edge or a single point. -/
theorem move_to_corner {h k : R} (xb : -1≤h ∧ h≤1) (yb : -1≤k ∧ k≤1) :
  ∃ H K : R, (-1≤H ∧ H≤1) ∧ (-1≤K ∧ K≤1) ∧ Extends h k H K ∧
    ∃ l ∈ raw, ∃ m ∈ raw, (l.a:R)*m.b-(l.b:R)*m.a ≠ 0 ∧
      val l H K=(l.z:R) ∧ val m H K=(m.z:R) := by
  classical
  let allp := raw.flatMap (fun l => ([PLine l, NLine l] : List (Halfplane R)))
  let cs := allp.filter fun t => decide (t.atPt h k ≤ t.c)
  have start : Feasible cs h k := by
    intro l hl
    exact of_decide_eq_true (List.mem_filter.mp hl).2
  have pm {l : LL} (hl : l ∈ raw) (good : val l h k ≤ (l.z:R)) : PLine l ∈ cs :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨l,hl,by simp⟩,_root_.decide_eq_true good⟩
  have nm {l : LL} (hl : l ∈ raw) (good : (l.z:R) ≤ val l h k) : NLine l ∈ cs := by
    apply List.mem_filter.mpr
    constructor
    · exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    · apply _root_.decide_eq_true
      exact neg_line_fwd good
  have xp : (⟨1,0,1⟩ : Halfplane R) ∈ cs := by
    have rawx : (⟨1,0,1⟩ : LL) ∈ raw := mem_raw_bounds (by decide)
    have w := pm rawx (by grind [val])
    simpa [PLine,Ring.intCast_zero,Ring.intCast_one] using w
  have yp : (⟨0,1,1⟩ : Halfplane R) ∈ cs := by
    have rawy : (⟨0,1,1⟩ : LL) ∈ raw := mem_raw_bounds (by decide)
    have w := pm rawy (by grind [val])
    simpa [PLine,Ring.intCast_zero,Ring.intCast_one] using w
  obtain ⟨H,K,ok,L,hL,M,hM,ind,e1,e2⟩ := vertex_principle xp yp start
  have extd : Extends h k H K := by
    intro l hl
    constructor
    · intro v; exact ok _ (pm hl v)
    · intro v; exact neg_line_rev (ok _ (nm hl v))
  have hH : -1≤H ∧ H≤1 := by
    have e := extd (⟨1,0,-1⟩ : LL) (mem_raw_bounds (by decide))
    have f := extd (⟨1,0,1⟩ : LL) (mem_raw_bounds (by decide))
    grind [val]
  have hK : -1≤K ∧ K≤1 := by
    have e := extd (⟨0,1,-1⟩ : LL) (mem_raw_bounds (by decide))
    have f := extd (⟨0,1,1⟩ : LL) (mem_raw_bounds (by decide))
    grind [val]
  obtain ⟨l,hl,sl⟩ := List.mem_flatMap.mp (List.mem_filter.mp hL).1
  obtain ⟨m,hm,sm⟩ := List.mem_flatMap.mp (List.mem_filter.mp hM).1
  refine ⟨H,K,hH,hK,extd,l,hl,m,hm,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at sl sm
  rcases sl with rfl|rfl <;> rcases sm with rfl|rfl <;> grind [val,PLine,NLine,Halfplane.atPt]

def Realizes (v : Vtx) (H K : R) := (v.d:R)*H=(v.h:R) ∧ (v.d:R)*K=(v.k:R)

private theorem abs_bound (a : Int) {x : R} (bound : -1≤x ∧ x≤1) :
    -(ab a:R) ≤ (a:R)*x ∧ (a:R)*x ≤ (ab a:R) := by
  let u := ab a
  have nu : 0≤u := Int.natCast_nonneg _
  have cu := OrderedRing.nonneg_intCast_of_nonneg (R:=R) _ nu
  have r := scaleBounds cu bound.1 bound.2
  have choose : a=u ∨ a= -u := by dsimp [u,ab]; omega
  rcases choose with g|g
  · have w := congrArg (fun t:Int => (t:R)) g
    change -(u:R) ≤ (a:R)*x ∧ (a:R)*x ≤ (u:R)
    rw [w]; exact r
  · have w := congrArg (fun t:Int => (t:R)) g
    rw [Ring.intCast_neg] at w
    change -(u:R) ≤ (a:R)*x ∧ (a:R)*x ≤ (u:R)
    rw [w,Ring.neg_mul]
    exact ⟨by grind,by grind⟩

private theorem active_small {l:LL} {H K:R} (hl : l∈raw) (hb : -1≤H ∧ H≤1) (kb : -1≤K ∧ K≤1)
    (a : val l H K=(l.z:R)) : l∈small := by
  have b := List.all_eq_true.mp line_table l (List.mem_eraseDups.mp hl)
  simp only [boundLine,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at b
  have xa := abs_bound l.a hb; have yb := abs_bound l.b kb
  rcases b with (g|bad)|bad
  · exact g
  · have v := cast_lt (R:=R) bad; rw [Ring.intCast_neg,Ring.intCast_add] at v; grind [val]
  · have v := cast_lt (R:=R) bad; rw [Ring.intCast_add] at v; grind [val]

/-- Cramer's rule with kernel-checked exhaustive integer cross-multiplication.
No rational approximation or field embedding of an arbitrary real is assumed. -/
theorem corner_is_listed {H K : R} (hH : -1≤H ∧ H≤1) (hK : -1≤K ∧ K≤1)
    {l m : LL} (hl : l∈raw) (hm : m∈raw) (ind : (l.a:R)*m.b-(l.b:R)*m.a ≠ 0)
    (e1 : val l H K=(l.z:R)) (e2 : val m H K=(m.z:R)) :
    ∃ v ∈ listed, Realizes v H K := by
  have checked := pair_spec.mp (List.all_eq_true.mp (List.all_eq_true.mp raw_table l (active_small hl hH hK e1)) m (active_small hm hH hK e2))
  have dd : (det l m:R) ≠ 0 := by simpa [det,Ring.intCast_sub,Ring.intCast_mul] using ind
  rcases checked with zero|⟨pos,rest⟩
  · rw [zero,Ring.intCast_zero] at dd; contradiction
  have P := OrderedRing.pos_intCast_of_pos (R := R) _ pos
  have step (u v : R) (eq : u=v) (a:R) : a*u=a*v := congrArg (fun w=>a*w) eq
  have m1 := step _ _ e1 (m.b:R); have m2 := step _ _ e2 (l.b:R)
  have m3 := step _ _ e2 (l.a:R); have m4 := step _ _ e1 (m.a:R)
  have DH : (det l m:R)*H=(hnum l m:R) := by
    simp only [det,hnum,Ring.intCast_sub,Ring.intCast_mul]
    grind [val]
  have DK : (det l m:R)*K=(knum l m:R) := by
    simp only [det,knum,Ring.intCast_sub,Ring.intCast_mul]
    grind [val]
  have NH : (den l m:R)*H=(nh l m:R) := by
    have z := step _ _ DH (sg l m:R)
    simp only [den,nh,Ring.intCast_mul]; grind
  have NK : (den l m:R)*K=(nk l m:R) := by
    have z := step _ _ DK (sg l m:R)
    simp only [den,nk,Ring.intCast_mul]; grind
  have bh := scaleBounds (Std.le_of_lt P) hH.1 hH.2
  have bk := scaleBounds (Std.le_of_lt P) hK.1 hK.2
  rcases rest with bad|bad|bad|bad|⟨v,hv,vh,vk⟩
  · have z := cast_lt (R:=R) bad; rw [Ring.intCast_neg] at z; grind
  · have z := cast_lt (R:=R) bad; grind
  · have z := cast_lt (R:=R) bad; rw [Ring.intCast_neg] at z; grind
  · have z := cast_lt (R:=R) bad; grind
  · refine ⟨v,hv,?_⟩
    have a := congrArg (fun n : Int => (n:R)) vh
    have b := congrArg (fun n : Int => (n:R)) vk
    simp only [Ring.intCast_mul] at a b
    have i1 := step _ _ NH (v.d:R)
    have i2 := step _ _ NK (v.d:R)
    have c1 : (den l m:R)*((v.d:R)*H-(v.h:R))=0 := by grind
    have c2 : (den l m:R)*((v.d:R)*K-(v.k:R))=0 := by grind
    have iv := Field.inv_mul_cancel (a:=(den l m:R)) (Preorder.ne_of_gt P)
    have r1 := step _ _ c1 ((den l m:R)⁻¹)
    have r2 := step _ _ c2 ((den l m:R)⁻¹)
    rw [←Semiring.mul_assoc,iv,Semiring.one_mul,Semiring.mul_zero] at r1 r2
    grind [Realizes]

#print axioms raw_table
#print axioms corner_is_listed
end Crescents
