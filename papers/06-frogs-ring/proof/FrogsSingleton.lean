import FrogsUnequal
set_option linter.unusedSimpArgs false

/-! The exact off-diagonal spectrum when a single black frog faces p≥3 white
frogs. We use an integer coordinate-difference potential and explicit circuits.
All legality is by the literal rules in FrogsRing. -/
namespace FrogsRing
open Tile Frog

/-- Sum of ordinary indices of black frogs minus that of holes. With one
of each this is precisely black stone minus hole stone (the cut is fixed). -/
def slope (x : Word) : Int := (x.count B : Int) - (x.count H : Int)
def gap : Word → Int
  | [] => 0
  | _::s => gap s + slope s

theorem gap_append (x y : Word) :
    gap (x++y)=gap x + gap y + (x.length:Int)*slope y := by
  induction x with
  | nil => simp [gap,slope]
  | cons a x ih =>
    simp [gap,ih,slope,List.count_append,Int.add_mul]; omega

theorem gap_zero {x : Word} (hB : x.count B=0) (hH : x.count H=0) :
    gap x=0 := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    cases a <;> simp [List.count_cons] at hB hH <;> simp [gap,slope,hB,hH,ih hB hH]

/-- Three levels, 0,1,2, separated at unwrapped gaps 2−L and 3. -/
def height (L : Nat) (u : Int) : Nat :=
  if 3 ≤ u then 2 else if u+(L:Int) ≤ 2 then 0 else 1

theorem height_mono {L : Nat} {u v : Int} (h : u≤v) : height L u ≤ height L v := by
  unfold height; (repeat' split) <;> omega
theorem height_wrapW {L : Nat} {u v : Int} (h : u ≤ v+(L:Int)) :
    height L u ≤ height L v+1 := by
  unfold height; (repeat' split) <;> omega
theorem height_middle {L : Nat} (h : 5≤L) {u : Int} (hu : -2≤u) (hv : u≤2) :
    height L u=1 := by unfold height; (repeat' split) <;> omega
theorem height_low {L : Nat} (h : 5≤L) {u : Int} (hu : u+(L:Int)≤2) :
    height L u=0 := by unfold height; (repeat' split) <;> omega
theorem height_high {L : Nat} {u : Int} (hu : 3≤u) :
    height L u=2 := by simp [height,hu]

theorem inside_white_ineq {u v : Word} :
    gap (u ++ [W,H] ++ v) ≤ gap (u ++ [H,W] ++ v) ∧
    gap (u ++ [W,B,H] ++ v) ≤ gap (u ++ [H,B,W] ++ v) := by
  simp [gap_append,gap,slope,List.count_cons,Int.mul_add,Int.mul_sub,Int.add_mul]; omega

theorem inside_black_gap (u v : Word)
    (huB : u.count B=0) (huH : u.count H=0) (hvB : v.count B=0) (hvH : v.count H=0) :
    gap (u++[H,B]++v)=1 ∧ gap (u++[B,H]++v)= -1 ∧
    gap (u++[H,W,B]++v)=2 ∧ gap (u++[B,W,H]++v)= -2 := by
  simp [gap_append,gap,slope,List.count_cons,gap_zero huB huH,gap_zero hvB hvH,huB,huH,hvB,hvH]

/-- A single legal move cannot decrease height plus the white winding minus
twice the black winding. The special low-to-high move is a black cut crossing. -/
theorem height_step {L a b x y} (e : Move x y a b) (hB : x.count B=1)
    (hH : x.count H=1) (hL : x.length=L) (h5 : 5≤L) :
    height L (gap x) + 2*b ≤ height L (gap y) + a := by
  cases e with
  | inside u v e =>
    cases e with
    | ws => simpa using height_mono (L:=L) (inside_white_ineq (u:=u) (v:=v)).1
    | wj => simpa using height_mono (L:=L) (inside_white_ineq (u:=u) (v:=v)).2
    | bs =>
      simp [List.count_cons] at hB hH
      obtain ⟨q,r,_,_⟩ := inside_black_gap u v (by omega) (by omega) (by omega) (by omega)
      rw [q,r,height_middle h5 (by decide) (by decide),height_middle h5 (by decide) (by decide)]; decide
    | bj =>
      simp [List.count_cons] at hB hH
      obtain ⟨_,_,q,r⟩ := inside_black_gap u v (by omega) (by omega) (by omega) (by omega)
      rw [q,r,height_middle h5 (by decide) (by decide),height_middle h5 (by decide) (by decide)]; decide
  | ws m =>
    simp only [Nat.mul_zero,Nat.add_zero]; apply height_wrapW
    simp [gap_append,gap,slope,List.count_cons,Int.mul_add,Int.add_mul,Int.mul_sub] at *
    omega
  | wj₁ m =>
    simp only [Nat.mul_zero,Nat.add_zero]; apply height_wrapW
    simp [gap_append,gap,slope,List.count_cons,Int.mul_add,Int.add_mul,Int.mul_sub] at *
    omega
  | wj₂ m =>
    simp only [Nat.mul_zero,Nat.add_zero]; apply height_wrapW
    simp [gap_append,gap,slope,List.count_cons,Int.mul_add,Int.add_mul,Int.mul_sub] at *
    omega
  | bs m =>
    simp [List.count_cons] at hB hH hL
    have g := gap_zero (x:=m) (by omega) (by omega)
    rw [height_low h5 (by simp [gap_append,gap,slope,List.count_cons,g] at *; omega),
        height_high (by simp [gap_append,gap,slope,List.count_cons,g] at *; omega)]
    simp
  | bj₁ m =>
    simp [List.count_cons] at hB hH hL
    have g := gap_zero (x:=m) (by omega) (by omega)
    rw [height_low h5 (by simp [gap_append,gap,slope,List.count_cons,g] at *; omega),
        height_high (by simp [gap_append,gap,slope,List.count_cons,g] at *; omega)]
    simp
  | bj₂ m =>
    simp [List.count_cons] at hB hH hL
    have g := gap_zero (x:=m) (by omega) (by omega)
    rw [height_low h5 (by simp [gap_append,gap,slope,List.count_cons,g] at *; omega),
        height_high (by simp [gap_append,gap,slope,List.count_cons,g] at *; omega)]
    simp

theorem Walk.length_eq {x y t a b} (e : Walk t a b x y) : x.length=y.length := by
  induction e with
  | nil => rfl
  | snoc e m ih =>
    apply ih.trans
    cases m with
    | inside u v k => cases k <;> simp
    | _ => simp

theorem height_walk {L a b t x y} (p : Walk t a b x y) (hB : x.count B=1)
    (hH : x.count H=1) (hL : x.length=L) (h5 : 5≤L) :
    height L (gap x) + 2*b ≤ height L (gap y) + a := by
  induction p with
  | nil => simp
  | snoc w m ih =>
    have localH := height_step m ((walk_counts w B).symm.trans hB)
      ((walk_counts w H).symm.trans hH) (w.length_eq.symm.trans hL) h5
    specialize ih hB hH hL
    simp only [Nat.mul_add]; omega

theorem singleton_obstruction {p t a b} (hp : 3≤p)
    (e : Walk t a b (initPQ p 1) (goalPQ p 1)) : 2*b≤a := by
  have h := height_walk (L:=p+2) e (by simp [initPQ,count_rep]) (by simp [initPQ,count_rep])
     (by simp [initPQ]) (by omega)
  have g : gap (List.replicate p W)=0 := gap_zero (by simp [count_rep]) (by simp [count_rep])
  have g₁ : gap (initPQ p 1)=1 := by simp [initPQ,gap_append,gap,slope,g,count_rep,List.replicate_succ]
  have g₂ : gap (goalPQ p 1)= -1 := by simp [goalPQ,gap_append,gap,slope,g,count_rep,List.replicate_succ]
  rw [g₁,g₂,height_middle (by omega) (by omega) (by omega),
            height_middle (by omega) (by omega) (by omega)] at h
  omega



/-- The clockwise vacancy–black pair flanked by the specified white blocks. -/
def stage (a b : Nat) := List.replicate a W ++ [H,B] ++ List.replicate b W

theorem one_shift (a b : Nat) : Linear (stage (a+1) b) (stage a (b+1)) := by
  have step : Linear [W,H,B] [W,B,H] := Linear.frame [W] [] (Linear.atom Atom.bs)
  have pair := step.trans (Linear.atom Atom.wj)
  simpa only [stage,List.replicate_succ' (n:=a) (a:=W),List.replicate_succ (n:=b) (a:=W),
       List.append_assoc,List.cons_append,List.nil_append] using
    (Linear.frame (List.replicate a W) (List.replicate b W) pair)

theorem shift_all (a b : Nat) : Linear (stage a b) (stage 0 (a+b)) := by
  induction a generalizing b with
  | zero => simpa using Linear.refl (stage 0 b)
  | succ a ih =>
    apply (one_shift a b).trans
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (b+1)

theorem reach_front (p) : Linear (initPQ p 1) (H::B::List.replicate p W) := by
  simpa [initPQ,stage,List.append_assoc] using shift_all p 0

theorem single_finish (p) : R 0 0 (initPQ p 1) (goalPQ p 1) := by
  have e : Linear (H::B::List.replicate p W) (B::H::List.replicate p W) := by
    simpa using Linear.frame [] (List.replicate p W) (Linear.atom Atom.bs)
  simpa [goalPQ] using ((reach_front p).trans e).realize

theorem step_whites (p : Nat) : Linear (List.replicate p W ++ [H]) (H::List.replicate p W) := by
  induction p with
  | zero => exact .refl _
  | succ p ih =>
    have a := Linear.frame [W] [] ih
    have b := Linear.frame [] (List.replicate p W) (Linear.atom Atom.ws)
    exact (by simpa [List.replicate_succ] using a :
      Linear (List.replicate (p+1) W ++ [H]) (W::H::List.replicate p W)).trans (by simpa [List.replicate_succ] using b)

theorem repW_snoc_frame (m) (v : Word) :
    List.replicate m W ++ W::v = List.replicate (m+1) W ++ v := by
  rw [List.replicate_succ']; simp

/-- Final cut-crossing white jump, available after marching the hole to zero. -/
theorem last_white_jump (m) :
    R 1 0 (H::(List.replicate (m+1) W ++ [B])) (initPQ (m+1) 1) := by
  have z := R.one (Move.wj₁ (List.replicate m W))
  simpa only [initPQ,show List.replicate 1 B=[B] from rfl,
    List.cons_append,List.append_assoc,List.nil_append,repW_snoc_frame,
    List.replicate_succ (n:=m) (a:=W)] using z

theorem single_white_loop (m) : R 1 0 (initPQ (m+1) 1) (initPQ (m+1) 1) := by
  have a : R 0 0 (initPQ (m+1) 1) (H::(List.replicate (m+1) W ++ [B])) := by
    simpa [initPQ,List.append_assoc] using (Linear.frame [] [B] (step_whites (m+1))).realize
  exact a.join (last_white_jump m)

/-- Move the adjacent vacancy/black pair once around the ring. -/
theorem single_double_loop (m) : R 2 1 (initPQ (m+1) 1) (initPQ (m+1) 1) := by
  let p := m+1
  have a : R 0 0 (initPQ p 1) (B::H::List.replicate p W) := single_finish p
  have b : R 1 0 (B::H::List.replicate p W) (B::(List.replicate p W ++ [H])) := by
    have h := R.one (Move.wj₂ (List.replicate m W))
    have cnt : List.replicate m W ++ [W]=List.replicate (m+1) W := List.replicate_succ'.symm
    simpa only [p,List.cons_append,cnt,List.replicate_succ (n:=m) (a:=W)] using h
  have c := R.one (Move.bs (List.replicate p W))
  exact ((a.join b).join c).join (last_white_jump m)

theorem one_all {p : Nat} (hp : 0<p) {a b : Nat} (h : 2*b≤a) :
    R a b (initPQ p 1) (goalPQ p 1) := by
  cases p with
  | zero => omega
  | succ m =>
    have z := (((single_double_loop m).repeat b).join ((single_white_loop m).repeat (a-2*b))).join (single_finish (m+1))
    simpa [Nat.mul_comm b 2,show 2*b+(a-2*b)=a by omega] using z

/-- Complete winding cone, independently of the length formula. -/
theorem singleton_windings {p a b : Nat} (hp : 3≤p) :
    R a b (initPQ p 1) (goalPQ p 1) ↔ 2*b≤a := by
  constructor
  · rintro ⟨t,g⟩; exact singleton_obstruction hp g
  · exact one_all (by omega)

/-- Full labelled attainable-length classification for a single black frog. -/
theorem singleton_spectrum {p k t : Nat} (hp : 3≤p) (hk : k<p) :
    attainablePQ p 1 k 0 t ↔ ∃ a b : Nat,
       2*b≤a ∧ a%p=k ∧ t=2*p+1+(p+1)*a+2*b := by
  rw [labelled_iff_shadowPQ (by omega) (by decide)]; constructor
  · rintro ⟨a,b,e,ha,_⟩
    refine ⟨a,b,singleton_obstruction hp e, by simpa [Nat.mod_eq_of_lt hk] using ha,?_⟩
    have g := length_from_wrapsPQ e
    simp at g; omega
  · rintro ⟨a,b,h,ha,ht⟩
    obtain ⟨u,e⟩ := one_all (p:=p) (by omega) h
    have g := length_from_wrapsPQ e
    have eqt : u=t := by simp at g; omega
    exact ⟨a,b,eqt ▸ e,by simpa [Nat.mod_eq_of_lt hk] using ha,by omega⟩

/-- Reflection plus interchanging colours identifies the two labelled
length questions (the corresponding rotation parameters change places). -/
theorem mirror_lengthPQ {p q t a b} (e : Walk t a b (initPQ p q) (goalPQ p q)) :
    Walk t b a (initPQ q p) (goalPQ q p) := by
  simpa only [initPQ,goalPQ,mir_append,mir_rep,swap,show mir [H]=[H] from rfl,
      List.append_assoc] using e.mirror

theorem mirror_attainablePQ {p q k l t} (hp : 0<p) (hq : 0<q) :
    attainablePQ p q k l t ↔ attainablePQ q p l k t := by
  rw [labelled_iff_shadowPQ hp hq,labelled_iff_shadowPQ hq hp]
  constructor <;> rintro ⟨a,b,e,ha,hb⟩ <;> exact ⟨b,a,mirror_lengthPQ e,hb,ha⟩

theorem singleton_white_spectrum {q l t : Nat} (hq : 3≤q) (hl : l<q) :
    attainablePQ 1 q 0 l t ↔ ∃ b a : Nat,
       2*a≤b ∧ b%q=l ∧ t=2*q+1+(q+1)*b+2*a := by
  exact (mirror_attainablePQ (by decide) (by omega)).trans (singleton_spectrum hq hl)

theorem four_vs_three (t : Nat) :
    attainablePQ 4 3 0 0 t ↔ ∃ a b : Nat, t=19+20*a+12*b := by
  simpa using (near_spectrum (p:=4) (q:=3) (k:=0) (l:=0) (t:=t)
    (by decide) (by decide) (by decide) (by decide) (by decide))
example : ¬attainablePQ 4 3 0 0 47 := by rw [four_vs_three]; omega

#print axioms singleton_spectrum
#print axioms singleton_white_spectrum
#print axioms mirror_attainablePQ
#print axioms singleton_windings
end FrogsRing



