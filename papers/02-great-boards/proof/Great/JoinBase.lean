import Great.Cut
namespace Great
@[simp] theorem inBoard (b i : Nat) : board b i = true ↔ i < 4*b+1 := by simp [board,reg]
@[simp] theorem outBoard (b i : Nat) : board b i = false ↔ 4*b+1 ≤ i := by simp [board,reg]
@[simp] theorem inShell (b n i : Nat) : shell b n i = true ↔ 4*b+1 ≤ i ∧ i<4*(b+n)+1 := by simp [shell,reg]
@[simp] theorem outShell (b n i : Nat) : shell b n i = false ↔ ¬(4*b+1 ≤ i ∧ i<4*(b+n)+1) := by simp [shell,reg]
theorem incOld (b : Nat) : Below (board b) (board (b+10)) := by intro i h; simp_all; omega
theorem incShell (b : Nat) : Below (shell b 10) (board (b+10)) := by intro i h; simp_all
theorem disOld (b : Nat) : Disj (board b) (shell b 10) := by intro i h; simp_all; omega
theorem disShell (b : Nat) : Disj (shell b 10) (board b) := by intro i h; simp_all
theorem board_decomp (b : Nat) : add (board b) (shell b 10) = board (b+10) := by
  funext i; by_cases E:i<4*b+1
  · have H : i<4*(b+10)+1 := by omega
    simp [add, (inBoard ..).mpr E, (inBoard ..).mpr H]
  · have H : 4*b+1≤i := by omega
    simp [add,board,shell,reg,E,H]

theorem vac_add {A V : State} {x} (dis : Disj A V) (h : A x=true) :
    add (vacancy A x) V = vacancy (add A V) x := by
  funext i; by_cases E:x=i
  · subst i; simp [add,vacancy,peg,dis _ h]
  · simp [add,vacancy,peg,E]
theorem add_peg_vacancy {u : State} {x : Nat} (hx:u x=true) : add (peg x) (vacancy u x)=u := by
  funext i; by_cases E:x=i
  · subst i; simp [add,vacancy,peg,hx]
  · simp [add,vacancy,peg,E]

theorem ring_vertex {r x : Nat} (h : onRing r x) : ∃ j, j<4 ∧ x=v r j := by
  unfold onRing at h
  have H : x-(4*r+1)<4 := by omega
  exact ⟨_,H,by simp only [v,Nat.mod_eq_of_lt H]; omega⟩
theorem ring_old {k i} (h : onRing k i) : board (k+1) i=true := by
  apply (inBoard ..).mpr; unfold onRing at h; omega
theorem ring_new {k i} (h : onRing k i) : shell k 10 i=true := by
  apply (inShell ..).mpr; unfold onRing at h; omega
theorem Play.support_from_vac {A u : State} {s i : Nat} (p : Play A (vacancy A s) u)
    (outside : A i=false) : u i=false := by rw [p.unchanged outside]; simp [vacancy,outside]
theorem oneStep {A s m} (g : Geom m) (e : Enabled A s m) : Play A s (toggled m s) := .cons g e (.nil _)

def Neutral : Prop := ∀ j, j<4 → Play (shell 0 11) (add (shell 1 10) (peg (v 0 j))) (peg (v 0 j))

theorem shell_everywhere (C : Universal (shell 0 10)) (b : Nat) : Universal (shell b 10) := by
  intro s t hs ht
  have hs0 := (inShell ..).mp hs; have ht0 := (inShell ..).mp ht
  have hs' : shell 0 10 (s-4*b)=true := (inShell ..).mpr (by omega)
  have ht' : shell 0 10 (t-4*b)=true := (inShell ..).mpr (by omega)
  have P := (C _ _ hs' ht').shift_out (k:=b) (by decide)
  rw [shift_vacancy,shift_peg,shift_shell,Nat.add_zero] at P
  have e1 : 4*b+(s-4*b)=s := by omega
  have e2 : 4*b+(t-4*b)=t := by omega
  rw [e1,e2] at P; exact P

theorem neutral_everywhere (C : Neutral) {b x : Nat} (h : onRing b x) :
    Play (shell b 11) (add (shell (b+1) 10) (peg x)) (peg x) := by
  obtain ⟨j,hj,rfl⟩ := ring_vertex h
  have P := (C j hj).shift_out (k:=b) (by decide)
  rw [shift_add,shift_shell,shift_peg,shift_shell,Nat.add_zero,shift_v,Nat.add_zero] at P
  exact P

theorem old_old (C : Neutral) {k s t : Nat}
    (hs : board (k+1) s=true) (p : Play (board (k+1)) (vacancy (board (k+1)) s) (peg t)) :
    Play (board (k+1+10)) (vacancy (board (k+1+10)) s) (peg t) := by
  obtain ⟨u,x,pre,uniq,post⟩ := p.cut k (vacancy_has (fun _ => ring_old) s) (not_two_peg _ _)
  have hpre := (pre.frame _ (disOld _)).mono (incOld _)
  rw [vac_add (disOld _) hs,board_decomp] at hpre
  have hmid := neutral_everywhere C uniq.1
  have d : Disj (shell k 11) (vacancy u x) := by
    intro i hi
    have hi' := (inShell ..).mp hi
    by_cases hb : board (k+1) i=true
    · have hb' := (inBoard ..).mp hb
      have rr : onRing k i := by unfold onRing; omega
      by_cases pe : u i=true
      · have E := uniq.2.2 i rr pe
        subst i; simp [vacancy,peg]
      · simp [vacancy,pe]
    · have he : board (k+1) i=false := by simpa using hb
      simp [vacancy,pre.support_from_vac he]
  have Q := (hmid.frame _ d).mono (B:=board (k+1+10)) (by
    intro i hi; have h := (inShell ..).mp hi; apply (inBoard ..).mpr; omega)
  rw [add_assoc,add_peg_vacancy uniq.2.1] at Q
  rw [add_comm u (shell (k+1) 10)] at hpre
  exact hpre.append (Q.append (post.mono (incOld _)))
end Great
