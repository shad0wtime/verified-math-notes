import Great.JoinBase
namespace Great

def switched (q : State) (x y : Nat) := add (vacancy q x) (peg y)

theorem bridge_begin {A q : State} {x m y : Nat}
    (xm:x≠m) (my:m≠y) (xy:x≠y)
    (ax:A x=false) (am:A m=true) (ay:A y=false)
    (qx:q x=true) (qm:q m=false) (qy:q y=false) :
    toggled ⟨x,m,y⟩ (add A q) = add (vacancy A m) (switched q x y) := by
  funext i
  by_cases E:x=i
  · subst i; simp [toggled,add,vacancy,peg,switched,ax,qx,xm,Ne.symm xm,Ne.symm xy]
  by_cases F:m=i
  · subst i; simp [toggled,add,vacancy,peg,switched,am,qm,xm,Ne.symm my]
  by_cases G:y=i
  · subst i; simp [toggled,add,vacancy,peg,switched,ay,qy,xy,my]
  · simp [toggled,add,vacancy,peg,switched,E,F,G]

theorem bridge_finish {q : State} {x m y : Nat}
    (xm:x≠m) (my:m≠y) (xy:x≠y)
    (qx:q x=true) (qm:q m=false) (qy:q y=false) :
    toggled ⟨y,m,x⟩ (add (peg m) (switched q x y)) = q := by
  funext i
  by_cases E:x=i
  · subst i; simp [toggled,add,vacancy,peg,switched,qx,Ne.symm xm,Ne.symm xy]
  by_cases F:m=i
  · subst i; simp [toggled,add,vacancy,peg,switched,qm,xm,Ne.symm my]
  by_cases G:y=i
  · subst i; simp [toggled,add,vacancy,peg,switched,qy,xy,my]
  · simp [toggled,add,vacancy,peg,switched,E,F,G]

theorem shell_shell {k s t : Nat} (O : Universal (board (k+1)))
    (hs : shell (k+1) 10 s = true)
    (p : Play (shell (k+1) 10) (vacancy (shell (k+1) 10) s) (peg t)) :
    Play (board (k+1+10)) (vacancy (board (k+1+10)) s) (peg t) := by
  obtain ⟨u,x,pre,uniq,post⟩ := p.cut (k+1) (vacancy_has (fun _ => ring_new) s) (not_two_peg _ _)
  obtain ⟨j,_,hj⟩ := ring_vertex uniq.1
  let m := v k (j+1)
  let y := v (k+1) (j+1)
  have hyR : onRing (k+1) y := on_v.mpr rfl
  have hxS : shell (k+1) 10 x=true := ring_new uniq.1
  have hyS : shell (k+1) 10 y=true := ring_new hyR
  have hmO : board (k+1) m=true := ring_old (on_v.mpr rfl)
  have xm : x≠m := by rw [hj]; dsimp [m,v]; omega
  have my : m≠y := by dsimp [m,y,v]; omega
  have xy : x≠y := by rw [hj]; dsimp [y,v]; omega
  have hxO := disShell _ _ hxS
  have hyO := disShell _ _ hyS
  have hxU := uniq.2.1
  have hyU : u y=false := by
    cases H:u y with
    | false => rfl
    | true => exact False.elim (xy (uniq.2.2 y hyR H).symm)
  have hmU : u m=false := pre.support_from_vac (disOld _ _ hmO)
  have g1 : Geom ⟨x,m,y⟩ := ⟨.side k j,Or.inl (by rw [hj]; rfl)⟩
  have g2 : Geom ⟨y,m,x⟩ := ⟨.side k j,Or.inr (by rw [hj]; rfl)⟩
  have hxB := incShell _ _ hxS
  have hyB := incShell _ _ hyS
  have hmB := incOld _ _ hmO
  have hpre := (pre.frame _ (disShell _)).mono (incShell _)
  rw [vac_add (disShell _) hs,add_comm (shell (k+1) 10) (board (k+1)),board_decomp,add_comm u (board (k+1))] at hpre
  have j1 := oneStep (s:=add (board (k+1)) u) g1
    ⟨hxB,hmB,hyB,by simp [add,hxU],by simp [add,hmO],by simp [add,hyO,hyU]⟩
  rw [bridge_begin xm my xy hxO hmO hyO hxU hmU hyU] at j1
  have ds : Disj (board (k+1)) (switched u x y) := by
    intro i hi
    have ui := pre.support_from_vac (disOld _ _ hi)
    have yi : y≠i := by intro e; rw [←e,hyO] at hi; contradiction
    simp [switched,add,vacancy,peg,ui,yi]
  have mid := ((O m m hmO hmO).frame _ ds).mono (incOld _)
  have j2 := oneStep (s:=add (peg m) (switched u x y)) g2
    ⟨hyB,hmB,hxB,by simp [switched,add,vacancy,peg],by simp [add,peg],
     by simp [switched,add,vacancy,peg,Ne.symm xm,Ne.symm xy]⟩
  rw [bridge_finish xm my xy hxU hmU hyU] at j2
  exact hpre.append (j1.append (mid.append (j2.append (post.mono (incShell _)))))
end Great
