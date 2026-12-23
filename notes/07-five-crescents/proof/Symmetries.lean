import Transfer
namespace Crescents
open Std Lean.Grind
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
theorem index_symmetries : ∀ i : Fin 64,
    rot i.val < 64 ∧ mir i.val < 64 ∧ xi (rot i.val) = -(yi i.val) ∧ yi (rot i.val) = xi i.val ∧
    xi (mir i.val) = -(xi i.val) ∧ yi (mir i.val)=yi i.val := by decide +kernel

theorem mem_ins (j i:Nat) (Q:Layout) : j∈insertTile i Q ↔ j=i ∨ j∈Q := by
  induction Q with
  | nil => simp [insertTile]
  | cons k ks ih => by_cases c:i≤k <;> simp [insertTile,c,ih,_root_.or_left_comm]

theorem mem_orderTiles (i:Nat) (Q:Layout) : i∈orderTiles Q ↔ i∈Q := by
  induction Q with
  | nil => simp [orderTiles]
  | cons k ks ih => simp [orderTiles,mem_ins,ih]

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Semiring.natCast Ring.intCast

theorem mirror_fit {Q:Layout} {p q h k:R} (legal:∀i∈Q,i<64) (fit:CarpetFits Q p q h k) :
    CarpetFits (Q.map mir) p (-q) (-h) k := by
  constructor
  · intro u v ⟨a,b,aa,ab,ba,bb,e1,e2⟩
    have w := fit.1 (-u) v ⟨-b,-a,by grind⟩
    grind
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    have tr := index_symmetries ⟨i,legal i hi⟩
    have X : (tileX (mir i):R) = -(tileX i:R) := by rw [tcx,tcx,tr.2.2.2.2.1,Ring.intCast_neg]
    have Y : (tileY (mir i):R) = (tileY i:R) := by rw [tcy,tcy,tr.2.2.2.2.2]
    intro ⟨u,v,⟨a,b,aa,ab,ba,bb,e1,e2⟩,tile⟩
    apply fit.2 i hi
    refine ⟨-u,v,⟨-b,-a,by grind⟩,?_⟩
    unfold TileInterior at tile ⊢; rw [X,Y] at tile; grind

theorem rotate_fit {Q:Layout} {p q h k:R} (legal:∀i∈Q,i<64) (fit:CarpetFits Q p q h k) :
    CarpetFits (Q.map rot) p q (-k) h := by
  constructor
  · intro u v ⟨a,b,aa,ab,ba,bb,e1,e2⟩
    have w := fit.1 v (-u) ⟨-b,a,by grind⟩
    grind
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    have tr := index_symmetries ⟨i,legal i hi⟩
    have X : (tileX (rot i):R) = -(tileY i:R) := by rw [tcx,tcy,tr.2.2.1,Ring.intCast_neg]
    have Y : (tileY (rot i):R) = (tileX i:R) := by rw [tcy,tcx,tr.2.2.2.1]
    intro ⟨u,v,⟨a,b,aa,ab,ba,bb,e1,e2⟩,tile⟩
    apply fit.2 i hi
    refine ⟨v,-u,⟨-b,a,by grind⟩,?_⟩
    unfold TileInterior at tile ⊢; rw [X,Y] at tile; grind

def Has29 (R:Type) [Field R] [LE R] [LT R] (Q : Layout) : Prop :=
  ∃ q h k:R, (q=3 ∨ q= -3) ∧ CarpetFits Q 7 q h k ∧ ((7:R)*7+q*q)/2=29

private def Legal (Q:Layout) := ∀i∈Q,i<64
private theorem rotlegal {Q:Layout} (g:Legal Q) : Legal (Q.map rot) := by
  intro j hj; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  exact (index_symmetries ⟨i,g i hi⟩).1
private theorem mirlegal {Q:Layout} (g:Legal Q) : Legal (Q.map mir) := by
  intro j hj; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  exact (index_symmetries ⟨i,g i hi⟩).2.1
private theorem rot29 {Q:Layout} (g:Legal Q) (fit:Has29 R Q) : Has29 R (Q.map rot) := by
  obtain ⟨q,h,k,s,v,ar⟩ := fit
  exact ⟨q,-k,h,s,rotate_fit g v,ar⟩
private theorem mir29 {Q:Layout} (g:Legal Q) (fit:Has29 R Q) : Has29 R (Q.map mir) := by
  obtain ⟨q,h,k,s,v,ar⟩ := fit
  exact ⟨-q,-h,k,by grind,mirror_fit g v,by grind⟩
private theorem orbit29 {Q P:Layout} (g:Legal Q) (fit:Has29 R Q) (hp:P∈orbit Q) : Has29 R P := by
  have rots (S T:Layout) (gs:Legal S) (hs:Has29 R S) (ht:T∈rotations S) : Has29 R T := by
    simp only [rotations,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact hs
    · exact rot29 gs hs
    · exact rot29 (rotlegal gs) (rot29 gs hs)
    · exact rot29 (rotlegal (rotlegal gs)) (rot29 (rotlegal gs) (rot29 gs hs))
  obtain ⟨T,ht,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hp)
  have hT : Has29 R T := by
    rcases List.mem_append.mp ht with a|b
    · exact rots Q _ g fit a
    · exact rots (Q.map mir) _ (mirlegal g) (mir29 g fit) b
  obtain ⟨q,h,k,s,hf,ar⟩ := hT
  exact ⟨q,h,k,s,⟨hf.1,fun i hi=>hf.2 i ((mem_orderTiles i _).mp hi)⟩,ar⟩

/-- Every one of the 32 distinct labelled runner-up candidates, not merely
the four displayed representatives, actually admits an area-29 carpet. -/
theorem all_32_attain (P:Layout) (hp:P∈copies) : Has29 R P := by
  obtain ⟨Q,hQ,hP⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hp)
  obtain ⟨h,k,fit,ar⟩ := runner_constructions (R:=R) _ hQ
  have hh := List.all_eq_true.mp representatives_dominate _ hQ
  have g : Legal Q := by
    intro i hi
    have all : (Q.all (·<64))=true := by simp only [Bool.and_eq_true_iff] at hh; exact hh.1.2
    exact of_decide_eq_true (List.all_eq_true.mp all i hi)
  exact orbit29 g ⟨3,h,k,Or.inl rfl,fit,ar⟩ hP
#print axioms index_symmetries
#print axioms all_32_attain
end Crescents
