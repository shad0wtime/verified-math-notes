import Sources

namespace Sowing.Descents
open Sowing

private def At (b : Nat → Nat) (x : Nat) := ∃ t, b t=x

private theorem downward_constant (q : Nat → Prop) (back : ∀ j, q (j+1) → q j) :
    Eventually (fun j => q j ↔ q (j+1)) := by
  by_cases drop : ∃ r, ¬q r
  · obtain ⟨r,bad⟩ := drop
    have off (d : Nat) : ¬q (r+d) := by
      induction d with
      | zero => exact bad
      | succ d ih => exact fun h => ih (back _ h)
    refine ⟨r,?_⟩; intro t ht
    have eq : r+(t-r)=t := by omega
    have z := off (t-r)
    rw [eq] at z
    exact ⟨fun h => False.elim (z h),back t⟩
  · exact ⟨0,fun t _ => ⟨fun _ => Classical.byContradiction (fun h => drop ⟨t+1,h⟩),back t⟩⟩

private theorem common_cut {f : Nat → Nat → Prop} :
    ∀ p, (∀ r, r<p → Eventually (f r)) → ∃ T, ∀ r, r<p → ∀ t, T≤t → f r t := by
  intro p
  induction p with
  | zero => exact fun _ => ⟨0,by intro r h; omega⟩
  | succ p ih =>
    intro all
    obtain ⟨A,ha⟩ := ih (fun r h => all r (by omega))
    obtain ⟨B,hb⟩ := all p (by omega)
    refine ⟨max A B,?_⟩
    intro r hr t ht
    by_cases e : r=p
    · subst r; exact hb t (by omega)
    · exact ha r (by omega) t (by omega)

theorem predecessor_implies_periodic {P C : Nat} {q : Nat → Prop} (hp : 0<P)
    (back : ∀ x, C≤x → q (x+P) → q x) :
    Eventually (fun x => q x ↔ q (x+P)) := by
  have each (r : Nat) : Eventually (fun j => q (C+r+j*P) ↔ q (C+r+(j+1)*P)) := by
    apply downward_constant (fun j => q (C+r+j*P))
    intro j h
    apply back _ (by omega)
    simpa [Nat.succ_mul,Nat.add_assoc] using h
  obtain ⟨T,ht⟩ := common_cut (f:=fun r j => q (C+r+j*P) ↔ q (C+r+(j+1)*P)) P (fun r _ => each r)
  refine ⟨C+T*P,?_⟩; intro x hx
  let n := x-C
  let r := n%P
  let j := n/P
  have hr : r<P := Nat.mod_lt _ hp
  have hj : T≤j := (Nat.le_div_iff_mul_le hp).mpr (by dsimp [n]; omega)
  have eq : C+r+j*P=x := by
    have e := Nat.mod_add_div n P
    rw [Nat.mul_comm P (n/P)] at e
    dsimp [r,j,n] at *; omega
  have z := ht r hr j hj
  have nex : C+r+(j+1)*P=x+P := by rw [Nat.succ_mul]; omega
  simpa only [eq,nex] using z

private theorem index_le {b : Nat → Nat} (inc : Increasing b) {t u : Nat} (v : b t≤b u) : t≤u := by
  by_cases e : t≤u
  · exact e
  · have := start_order inc (t:=u) (u:=t) (by omega)
    omega

/-- Translation preserves the next member of an eventually periodic range. -/
private theorem translate_next {b : Nat → Nat} (inc : Increasing b) {P C : Nat}
    (period : ∀ x, C≤x → (At b x ↔ At b (x+P))) {t u : Nat}
    (after : C≤b t) (same : b u=b t+P) : b (u+1)=b (t+1)+P := by
  have bt := inc t
  have bu := inc u
  obtain ⟨v,eq⟩ := (period (b (t+1)) (by omega)).mp ⟨t+1,rfl⟩
  have uv : u+1≤v := by
    by_cases h : v≤u
    · have := start_order inc h
      omega
    · omega
  have up := start_order inc uv
  by_cases e : b (u+1)=b (t+1)+P
  · exact e
  · let x := b (u+1)-P
    have val : x+P=b (u+1) := by dsimp [x]; omega
    obtain ⟨w,ew⟩ := (period x (by omega)).mpr ⟨u+1,val.symm⟩
    by_cases h : w≤t
    · have := start_order inc h
      omega
    · have := start_order inc (t:=t+1) (u:=w) (by omega)
      omega

theorem range_period_enumeration {b : Nat → Nat} (inc : Increasing b) {P : Nat} (hp : 0<P)
    (per : Eventually (fun x => At b x ↔ At b (x+P))) :
    ∃ m, 0<m ∧ Eventually (fun t => b (t+m)=b t+P) := by
  obtain ⟨C,K⟩ := per
  have top : C≤b C := start_growth inc C
  obtain ⟨u,eq⟩ := (K (b C) top).mp ⟨C,rfl⟩
  let m := u-C
  have cm : C+m=u := by dsimp [m]; have upper := index_le inc (show b C≤b u by omega); omega
  have pos : 0<m := by
    by_cases em : m=0
    · rw [em] at cm; simp at cm; subst u; omega
    · omega
  have translated (j : Nat) : b (C+j+m)=b (C+j)+P := by
    induction j with
    | zero => simpa [cm] using eq
    | succ j ih =>
      have e := translate_next inc K (t:=C+j) (u:=C+j+m) (by have := start_growth inc (C+j); omega) ih
      have reorder : C+(j+1)+m=(C+j+m)+1 := by omega
      exact (congrArg b reorder).trans e
  refine ⟨m,pos,C,?_⟩
  intro t h
  have eq : C+(t-C)=t := by omega
  simpa only [eq] using translated (t-C)

/-- An infinite scoring history cannot have strictly increasing ordinary starts
on a board initially uniform outside a finite prefix. This combines the direct
token-origin theorem with the actual-game periodic-stream obstruction. -/
theorem increasing_uniform_impossible (G : History) (inc : Increasing G.start) {k : Nat}
    (tail : Eventually (fun d => G.pile 0 d=k)) : False := by
  obtain ⟨C,back⟩ := uniform_predecessor G inc tail
  let b := B G
  have binc : Increasing b := by
    intro t
    have := inc t
    dsimp [b,B]; omega
  have p : Eventually (fun x => At b x ↔ At b (x+(k+1))) := by
    apply predecessor_implies_periodic (C:=C) (by omega)
    rintro x hx ⟨t,eq⟩
    change B G t = x+(k+1) at eq
    obtain ⟨u,ex⟩ := back t (by omega)
    exact ⟨u,by dsimp [b]; omega⟩
  obtain ⟨m,pm,T,ht⟩ := range_period_enumeration binc (by omega) p
  have base := ht T (Nat.le_refl _)
  change B G (T+m)=B G T+(k+1) at base
  have advance := start_order inc (t:=T) (u:=T+m) (by omega)
  unfold B at base
  let a := k+1-m
  have aPos : 0<a := by dsimp [a]; omega
  apply periodic_start_obstruction G (m:=m) (a:=a) aPos
  · exact fun d => ⟨d+1,fun t h => by have := start_growth inc t; omega⟩
  · refine ⟨T,?_⟩; intro t he
    have z := ht t he
    change B G (t+m)=B G t+(k+1) at z
    unfold B at z
    dsimp [a]; omega
  · obtain ⟨D,hd⟩ := tail
    exact ⟨D,fun d h => (hd d h).trans (hd (d+a) (by omega)).symm⟩

/-- Dropping any finite number of turns from an infinite history gives a
history in the same physical model. -/
def after (G : History) (T : Nat) : History where
  start j := G.start (T+j)
  pile j d := G.pile (T+j) d
  hand j d := G.hand (T+j) d
  move j d := G.move (T+j) d
  support j d := G.support (T+j) d
  score j := G.score (T+j)

private theorem finite_perturbation (G : History) {k : Nat}
    (tail : Eventually (fun d => G.pile 0 d=k)) (t : Nat) :
    Eventually (fun d => G.pile t d=k) := by
  induction t with
  | zero => exact tail
  | succ t ih =>
    obtain ⟨D,old⟩ := ih
    refine ⟨max D (G.start t+1),?_⟩
    intro d hd
    have right : G.start t<d := by omega
    have p := G.move t d
    rw [(G.support t (d+1)).mpr (by omega),(G.support t d).mpr right] at p
    have prev := old d (by omega)
    change G.pile t d=k at prev
    rw [prev] at p
    cases k <;> simp_all [choices]

/-- Hence any infinite history from an eventually uniform board has infinitely
many non-increasing adjacent start pairs. Equality is separately impossible. -/
theorem eventually_increasing_uniform_impossible (G : History) {k : Nat}
    (tail : Eventually (fun d => G.pile 0 d=k))
    (inc : Eventually (fun t => G.start t < G.start (t+1))) : False := by
  obtain ⟨T,h⟩ := inc
  apply increasing_uniform_impossible (after G T) (k:=k)
  · intro t; exact h (T+t) (by omega)
  · simpa only [after,Nat.add_zero] using finite_perturbation G tail T

/-- A free start empties its pit. Starting there again on the very next turn
would require taking a seed from that empty pit. -/
theorem adjacent_starts_ne (G : History) (t : Nat) : G.start t ≠ G.start (t+1) := by
  intro eq
  let d := G.start t
  have next : G.start (t+1)=d := eq.symm
  have hs := G.move t d
  have hn := G.move (t+1) d
  have z₁ := (G.support t (d+1)).mpr (by dsimp [d]; omega)
  have z₂ := (G.support (t+1) (d+1)).mpr (by omega)
  have p₁ : G.hand t d≠0 := by have := G.support t d; dsimp [d] at *; omega
  have p₂ : G.hand (t+1) d≠0 := by have := G.support (t+1) d; omega
  rw [z₁] at hs
  rw [z₂] at hn
  have empty : G.pile (t+1) d=0 := by
    cases v : G.pile t d <;> simp [choices,v,p₁] at hs <;> simp_all
  simp [empty,choices,p₂] at hn

/-- Every infinite successful finite-start history on an initially uniform
tail has downward start moves arbitrarily late. -/
theorem descents_arbitrarily_late (G : History) {k : Nat}
    (tail : Eventually (fun d => G.pile 0 d=k)) :
    ∀ T, ∃ t, T≤t ∧ G.start (t+1)<G.start t := by
  intro T
  apply Classical.byContradiction
  intro none
  apply eventually_increasing_uniform_impossible G tail
  refine ⟨T,?_⟩; intro t ht
  have ne := adjacent_starts_ne G t
  by_cases descent : G.start (t+1)<G.start t
  · exact False.elim (none ⟨t,ht,descent⟩)
  · omega

#print axioms descents_arbitrarily_late
#print axioms predecessor_implies_periodic
#print axioms increasing_uniform_impossible
#print axioms eventually_increasing_uniform_impossible
end Sowing.Descents

