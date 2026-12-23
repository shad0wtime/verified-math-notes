import K1
import Inverse
set_option maxRecDepth 100000
open Sowing
namespace OneSeedPattern
private theorem r0 : Realizes 1 0 K1.a0 := realizes0 1
private def inv1 : InverseMap := #[(0,0),(0,1),(0,2)]
private theorem r1 : Realizes 1 1 K1.a1 := realizes_succ r0 (t:=inv1) (by decide +kernel) (by decide) (by rfl)
private def inv2 : InverseMap := #[(0,0),(1,0),(0,1),(2,0),(0,2),(1,2),(1,1),(2,1),(1,3),(2,2)]
private theorem r2 : Realizes 1 2 K1.a2 := realizes_succ r1 (t:=inv2) (by decide +kernel) (by decide) (by rfl)
private def inv3 : InverseMap := #[(0,0),(1,0),(2,0),(3,0),(4,0),(1,2),(6,1),(2,2),(3,1),(4,1),(1,3),(2,3),(3,2),(4,2),(5,1),(7,2),(8,1),(9,2)]
private theorem r3 : Realizes 1 3 K1.a3 := realizes_succ r2 (t:=inv3) (by decide +kernel) (by decide) (by rfl)
private def inv4 : InverseMap := #[(0,0),(2,0),(4,0),(2,2),(4,1),(2,3),(4,2),(6,1),(7,1),(9,2),(11,1),(13,2)]
private theorem r4 : Realizes 1 4 K1.a4 := realizes_succ r3 (t:=inv4) (by decide +kernel) (by decide) (by rfl)
private def inv5 : InverseMap := #[(0,0),(1,0),(2,0),(3,0),(1,2),(4,0),(2,1),(5,0),(1,3),(6,0),(2,2),(7,1),(3,1),(4,2),(5,1),(6,2)]
private theorem r5 : Realizes 1 5 K1.a5 := realizes_succ r4 (t:=inv5) (by decide +kernel) (by decide) (by rfl)
private def inv6 : InverseMap := #[(0,0),(1,0),(2,0),(1,2),(2,1),(1,3),(2,2),(3,1),(5,2),(7,1),(9,2),(11,1)]
private theorem r6 : Realizes 1 6 K1.a6 := realizes_succ r5 (t:=inv6) (by decide +kernel) (by decide) (by rfl)
private def inv7 : InverseMap := #[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,1)]
private theorem r7 : Realizes 1 7 K1.a7 := realizes_succ r6 (t:=inv7) (by decide +kernel) (by decide) (by rfl)

/-- Singleton forced suffix, with no acceptance before its end. -/
private inductive OnlyPath (g : Graph) : Nat → Word → Prop
  | done {q} : node g q = ⟨true,[]⟩ → OnlyPath g q []
  | step {q v j vs} : node g q = ⟨false,[(v,j)]⟩ →
          OnlyPath g j vs → OnlyPath g q (v::vs)

private theorem only_iff {g q want} (h : OnlyPath g q want) :
    ∀ got, Accept g q got ↔ got=want := by
  induction h with
  | done e =>
    intro got; cases got <;> simp [Accept,e]
  | step e _ ih =>
    intro got; cases got with
    | nil => simp [Accept,e]
    | cons v vs =>
      simp [Accept,e]
      constructor
      · rintro ⟨s,⟨hv,hs⟩,hw⟩
        subst s; exact ⟨hv,(ih vs).mp hw⟩
      · rintro ⟨hv,hvs⟩
        exact ⟨_,⟨hv,rfl⟩,(ih vs).mpr hvs⟩

def tail : Word := [1,0,1,1,0,1,0,0]
private theorem fixed : OnlyPath K1.a7 3 tail :=
  .step (j:=4) (by rfl) (.step (j:=5) (by rfl) (.step (j:=6) (by rfl)
   (.step (j:=7) (by rfl) (.step (j:=8) (by rfl) (.step (j:=9) (by rfl)
    (.step (j:=10) (by rfl) (.step (j:=11) (by rfl) (.done (by rfl)))))))))

def cycles : Nat → Word
  | 0 => 0::tail
  | n+1 => 2::0::cycles n

private theorem exit1 {w} (h : Accept K1.a7 1 w) :
    ∃ u, w=0::u ∧ Accept K1.a7 2 u := by
  cases w with
  | nil => contradiction
  | cons z zs =>
    obtain ⟨j,hj,hy⟩ := h
    change (z,j) ∈ [(0,2)] at hj
    simp at hj
    obtain ⟨rfl,rfl⟩ := hj
    exact ⟨_,rfl,hy⟩

private theorem cycles_of_accept (w : Word) (h : Accept K1.a7 2 w) : ∃ m, w=cycles m := by
  cases w with
  | nil => contradiction
  | cons z zs =>
    obtain ⟨j,hj,hy⟩ := h
    change (z,j) ∈ [(0,3),(2,1)] at hj
    simp at hj
    rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨0,congrArg (List.cons 0) ((only_iff fixed zs).mp hy)⟩
    · obtain ⟨x,he,hx⟩ := exit1 hy
      subst zs
      obtain ⟨m,hm⟩ := cycles_of_accept x hx
      exact ⟨m+1,congrArg (fun a => 2::0::a) hm⟩
termination_by w.length

private theorem accepts_cycles (n) : Accept K1.a7 2 (cycles n) := by
  induction n with
  | zero => exact ⟨3,by decide, (only_iff fixed tail).mpr rfl⟩
  | succ n ih => exact ⟨1,by decide,2,by decide,ih⟩

def shape (a b : Nat) := List.replicate a 1 ++ (0::0::cycles b)

private theorem shape_of_accept (w : Word) (h : Accept K1.a7 0 w) :
    ∃ a b, w=shape a b := by
  induction w with
  | nil => contradiction
  | cons z zs ih =>
    obtain ⟨j,hj,hy⟩ := h
    change (z,j) ∈ [(0,1),(1,0)] at hj
    simp at hj
    rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨x,he,hx⟩ := exit1 hy
      obtain ⟨m,hm⟩ := cycles_of_accept x hx
      exact ⟨0,m,by simp [he,hm,shape]⟩
    · obtain ⟨a,b,e⟩ := ih hy
      exact ⟨a+1,b,by simp [shape,List.replicate_succ] at *; exact e⟩

private theorem accept_shape (a b : Nat) : Accept K1.a7 0 (shape a b) := by
  induction a with
  | zero => exact ⟨1,by decide,2,by decide,accepts_cycles _⟩
  | succ a ih =>
    change Accept K1.a7 0 (1::shape a b)
    exact ⟨0,by decide,ih⟩

/-- Every board, in both directions, after exactly seven scores:
1* 00 (20)* 010110100, read from the far left toward the store. -/
theorem exact_seventh_board (w : Word) : Play 1 w.length 7 w ↔ ∃ a b, w=shape a b :=
  ⟨fun h => shape_of_accept w (K1.c7 _ w h),
   fun ⟨a,b,e⟩ => r7 w (e ▸ accept_shape a b)⟩

#print axioms exact_seventh_board
end OneSeedPattern
