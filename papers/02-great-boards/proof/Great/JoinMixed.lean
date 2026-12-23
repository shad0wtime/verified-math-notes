import Great.JoinBase

namespace Great

/- On a positive ray, A and B lie in the old board while C and D
lie in its new shell.  Given just A in the old board and a full shell,
D over C to B followed by A over B to C transfers the vacancy to D
and empties the old board. -/
private theorem mixed_bridge {W H : State} {a b c d : Nat}
    (g₁ : Geom ⟨d,c,b⟩) (g₂ : Geom ⟨a,b,c⟩)
    (wa : W a=true) (wb : W b=true) (wc : W c=true) (wd : W d=true)
    (ha : H a=false) (hb : H b=false) (hc : H c=true) (hd : H d=true)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    Play W (add (peg a) H) (vacancy H d) := by
  apply Play.cons (m:=⟨d,c,b⟩) g₁
  · exact ⟨wd,wc,wb,by simp [add,hd],by simp [add,hc],by simp [add,peg,ab,hb]⟩
  apply Play.cons (m:=⟨a,b,c⟩) g₂
  · refine ⟨wa,wb,wc,?_,?_,?_⟩ <;>
      simp [toggled,add,peg,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm ad,
        Ne.symm bc,Ne.symm bd,Ne.symm cd,ha,hb,hc]
  apply Eq.rec (motive := fun q _ => Play W q (vacancy H d)) (Play.nil (vacancy H d))
  funext i
  by_cases A : a=i
  · subst i; simp [toggled,add,peg,vacancy,ha,Ne.symm ab,Ne.symm ac,Ne.symm ad]
  by_cases B : b=i
  · subst i; simp [toggled,add,peg,vacancy,hb,ab,Ne.symm bc,Ne.symm bd]
  by_cases C : c=i
  · subst i; simp [toggled,add,peg,vacancy,hc,ac,bc,Ne.symm cd]
  by_cases D : d=i
  · subst i; simp [toggled,add,peg,vacancy,hd,ad,bd,cd]
  · simp [toggled,add,peg,vacancy,A,B,C,D]

/-- A vacancy in the old board can finish at any prescribed shell hole. -/
theorem old_shell {k s t : Nat} (O : Universal (board (k+4)))
    (S : Universal (shell (k+4) 10)) (hs : board (k+4) s=true)
    (ht : shell (k+4) 10 t=true) :
    Play (board (k+4+10)) (vacancy (board (k+4+10)) s) (peg t) := by
  let a := v k 0
  let b := v (k+2) 3
  let c := v (k+4) 2
  let d := v (k+6) 1
  have oa : board (k+4) a=true := (inBoard ..).mpr (by dsimp [a,v]; omega)
  have ob : board (k+4) b=true := (inBoard ..).mpr (by dsimp [b,v]; omega)
  have hc : shell (k+4) 10 c=true := (inShell ..).mpr (by dsimp [c,v]; omega)
  have hd : shell (k+4) 10 d=true := (inShell ..).mpr (by dsimp [d,v]; omega)
  have first := ((O s a hs oa).frame _ (disOld _)).mono (incOld _)
  rw [vac_add (disOld _) hs,board_decomp] at first
  have g₁ : Geom ⟨d,c,b⟩ := ⟨.radial (k+2) 3, Or.inr rfl⟩
  have g₂ : Geom ⟨a,b,c⟩ := ⟨.radial k 0, Or.inl rfl⟩
  have mid := mixed_bridge g₁ g₂ (incOld _ _ oa) (incOld _ _ ob)
    (incShell _ _ hc) (incShell _ _ hd) (disOld _ _ oa) (disOld _ _ ob) hc hd
    (by dsimp [a,b,v]; omega) (by dsimp [a,c,v]; omega) (by dsimp [a,d,v]; omega)
    (by dsimp [b,c,v]; omega) (by dsimp [b,d,v]; omega) (by dsimp [c,d,v]; omega)
  exact first.append (mid.append ((S d t hd ht).mono (incShell _)))

/-- Complementing a play and running it back exchanges its two endpoints. -/
theorem shell_old {k s t : Nat} (O : Universal (board (k+4)))
    (S : Universal (shell (k+4) 10)) (hs : shell (k+4) 10 s=true)
    (ht : board (k+4) t=true) :
    Play (board (k+4+10)) (vacancy (board (k+4+10)) s) (peg t) := by
  have p := (old_shell O S ht hs).dualize
  rw [dual_peg,dual_vacancy (incOld _ _ ht)] at p
  exact p

end Great
