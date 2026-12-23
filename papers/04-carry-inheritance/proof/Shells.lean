import Segments

namespace CarryInheritance.Recognition
open SymmetricCarries

def Upper (k g : Int) (first : Bool) (a z : Int) (w : Word) : Prop :=
  ∃ d, Seg ((w.len : Int)+1) k g a z d (extend w.len a z w.atD) ∧
    (first=true → w.len ≠ 0 ∧ 0<d w.len ∧ 0<d 0)

def Lower (m b : Int) (first : Bool) (v u : Int) (w : Word) : Prop :=
  ∃ c, Seg w.len m b v u w.atD c ∧
    (first=true → w.len ≠ 0 ∧ 0<w.atD ((w.len : Int)-1) ∧ 0<w.atD 0)

theorem lower_wrap {m b v u p q : Int} {first : Bool} {w : Word}
    (hv : Digit m v) (hu : Digit m u) :
    Lower m b first v u (.wrap p w q) ↔
    ∃ v' u', Q m b first v u v' u' p q ∧ Digit m v' ∧ Digit m u' ∧ Lower m b false v' u' w := by
  let n : Int := w.len
  have hn : 0≤n := by dsimp [n]; omega
  change (∃ c, Seg (n+2) m b v u (extend n p q w.atD) c ∧
    (first=true → w.len+2 ≠ 0 ∧ 0<extend n p q w.atD (n+2-1) ∧ 0<extend n p q w.atD 0)) ↔ _
  constructor
  · rintro ⟨c,s,fp⟩
    obtain ⟨s',p0⟩ := peel hn s
    have ep := extend_top (H:=p) (L:=q) (f:=w.atD) hn
    have eq := extend_zero n p q w.atD
    have dp := s.digits (n+1) (by omega) (by omega)
    have dq := s.digits 0 (by omega) (by omega)
    rw [ep] at dp
    rw [eq] at dq
    rw [ep,eq] at p0
    have pos (f : first = true) : 0<p ∧ 0<q := by
      simpa [show n+2-1=n+1 by omega,ep,eq] using (fp f).2
    refine ⟨c (n+1),c 1,⟨dp,dq,pos,p0⟩,s.carries _ (by omega) (by omega),
      s.carries _ (by omega) (by omega),shift c,?_,by simp⟩
    exact seg_congr hn s' (fun j h l => extend_in h l) (fun _ _ _ => rfl)
  · rintro ⟨v',u',⟨dp,dq,pos,pq⟩,_,_,c,inside,_⟩
    refine ⟨_,glue hn hv hu dp dq pq inside,?_⟩
    intro f
    simpa [show n+2-1=n+1 by omega,extend_top hn] using pos f

theorem upper_wrap {k g a z p q : Int} {first : Bool} {w : Word}
    (ha : Digit k a) (hz : Digit k z) :
    Upper k g first a z (.wrap p w q) ↔
    Digit k p ∧ Digit k q ∧ (∃ H L, Q k g first a z p q H L) ∧ Upper k g false p q w := by
  let n : Int := w.len
  have hn : 0≤n := by dsimp [n]; omega
  let C := extend n p q w.atD
  have C0 : C 0=q := by simp [C]
  have Ct : C (n+1)=p := extend_top hn
  let B := extend (n+2) a z C
  have inner (j : Int) (j0 : 0≤j) (jN : j≤n+1) : B (j+1)=C j :=
    extend_in j0 (by omega)
  have c0 : B 1=q := by simpa [C0] using inner 0 (by omega) (by omega)
  have ct : B (n+1+1)=p := by simpa [Ct] using inner (n+1) (by omega) (by omega)
  change (∃ d,Seg (n+2+1) k g a z d B ∧
    (first=true → w.len+2 ≠ 0 ∧ 0<d (n+2) ∧ 0<d 0)) ↔ _
  have nswap : n+2+1=(n+1)+2 := by omega
  constructor
  · rintro ⟨d,s,fp⟩
    rw [nswap] at s
    obtain ⟨s',pq⟩ := peel (show 0≤n+1 by omega) s
    rw [ct,c0] at s' pq
    have dp := s.carries (n+1+1) (by omega) (by omega)
    have dq := s.carries 1 (by omega) (by omega)
    rw [ct] at dp
    rw [c0] at dq
    refine ⟨dp,dq,⟨d (n+1+1),d 0,s.digits _ (by omega) (by omega),s.digits _ (by omega) (by omega),
      fun f => ?_,pq⟩,shift d,?_,by simp⟩
    · simpa [show n+1+1=n+2 by omega] using (fp f).2
    · exact seg_congr (by omega) s' (fun _ _ _ => rfl) inner
  · rintro ⟨_,_,⟨H,L,dH,dL,pos,pair⟩,d,inside,_⟩
    have newseg := glue (show 0≤n+1 by omega) ha hz dH dL pair inside
    rw [← nswap] at newseg
    change Seg (n+2+1) k g a z (extend (n+1) H L d) (extend (n+1+1) a z C) at newseg
    rw [show n+1+1=n+2 by omega] at newseg
    refine ⟨_,newseg,?_⟩
    intro f
    have t := extend_top (H:=H) (L:=L) (f:=d) (show 0≤n+1 by omega)
    rw [show n+1+1=n+2 by omega] at t
    simpa [t] using pos f

theorem seg_zero {k g a z : Int} {d c : Int → Int} :
    Seg 0 k g a z d c ↔ Digit k z ∧ a=z ∧ c 0=z := by
  constructor
  · intro s
    exact ⟨s.first ▸ s.carries 0 (by decide) (by decide),s.last.symm.trans s.first,s.first⟩
  · rintro ⟨ok,rfl,cc⟩
    refine ⟨fun j j0 jN => by omega,?_,cc,cc,fun j j0 jN => by omega⟩
    intro j j0 jN
    have : j=0 := by omega
    simpa [this,cc] using ok

theorem seg_one {k g a z : Int} {d c : Int → Int} :
    Seg 1 k g a z d c ↔ Digit g (d 0) ∧ Digit k z ∧ Digit k a ∧
      c 0=z ∧ c 1=a ∧ k*d 0+z=d 0+g*a := by
  constructor
  · intro s
    have e := s.col 0 (by decide) (by decide)
    exact ⟨s.digits 0 (by decide) (by decide),
      s.first ▸ s.carries 0 (by decide) (by decide),
      s.last ▸ s.carries 1 (by decide) (by decide),s.first,s.last,
      by simpa [s.first,s.last] using e⟩
  · rintro ⟨dd,dz,da,c0,c1,eq⟩
    refine ⟨?_,?_,c0,c1,?_⟩
    · intro j j0 jn; simpa [show j=0 by omega] using dd
    · intro j j0 jn
      by_cases h : j=0
      · simpa [h,c0] using dz
      · simpa [show j=1 by omega,c1] using da
    · intro j j0 jn; simpa [show j=0 by omega,c0,c1] using eq

theorem lower_empty {m b v u : Int} {first : Bool} (hu : Digit m u) :
    Lower m b first v u .empty ↔ first=false ∧ v=u := by
  constructor
  · rintro ⟨c,s,fp⟩
    have eq := (seg_zero.mp s).2.1
    cases first <;> simp_all [Word.len]
  · rintro ⟨rfl,eq⟩
    exact ⟨fun _ => u,seg_zero.mpr ⟨hu,eq,rfl⟩,by simp⟩

theorem lower_one {m b v u x : Int} {first : Bool} (hv : Digit m v) (hu : Digit m u) :
    Lower m b first v u (.single x) ↔
      Digit b x ∧ (first=true → 0<x) ∧ m*x+u=x+b*v := by
  constructor
  · rintro ⟨c,s,fp⟩
    obtain ⟨dx,_,_,_,_,eq⟩ := seg_one.mp s
    exact ⟨dx,fun f => (fp f).2.2,eq⟩
  · rintro ⟨dx,pos,eq⟩
    exact ⟨extend 0 v u (fun _ => 0),seg_one.mpr ⟨dx,hu,hv,rfl,by simp [extend],eq⟩,
      fun f => ⟨by simp [Word.len],pos f,pos f⟩⟩

theorem upper_empty {k g a z : Int} {first : Bool} (ha : Digit k a) (hz : Digit k z) :
    Upper k g first a z .empty ↔
      first=false ∧ ∃ x, Digit g x ∧ k*x+z=x+g*a := by
  constructor
  · rintro ⟨d,s,fp⟩
    obtain ⟨dx,_,_,_,_,eq⟩ := seg_one.mp s
    constructor
    · cases first <;> simp_all [Word.len]
    · exact ⟨d 0,dx,eq⟩
  · rintro ⟨rfl,x,dx,eq⟩
    exact ⟨fun _ => x,seg_one.mpr ⟨dx,hz,ha,rfl,by simp [Word.len,extend],eq⟩,by simp⟩

theorem upper_one {k g a z x : Int} {first : Bool} (ha : Digit k a) (hz : Digit k z) :
    Upper k g first a z (.single x) ↔
      Digit k x ∧ ∃ H L, Q k g first a z x x H L := by
  let c : Int → Int := extend 1 a z (fun _ => x)
  have cm : c 1=x := by simp [c,extend]
  constructor
  · rintro ⟨d,s,fp⟩
    change Seg (0+2) k g a z d c at s
    obtain ⟨_,eq⟩ := peel (show 0≤(0:Int) by decide) s
    simp only [Int.zero_add,cm] at eq
    have dx := s.carries 1 (by decide) (by decide)
    rw [cm] at dx
    exact ⟨dx,d 1,d 0,s.digits _ (by decide) (by decide),s.digits _ (by decide) (by decide),
      fun f => (fp f).2,eq⟩
  · rintro ⟨dx,H,L,dH,dL,fp,pq⟩
    have center : Seg 0 k g x x (fun _ => 0) (fun _ => x) :=
      seg_zero.mpr ⟨dx,rfl,rfl⟩
    refine ⟨_,glue (show 0≤(0:Int) by decide) ha hz dH dL pq center,?_⟩
    intro f
    refine ⟨by simp [Word.len],?_,?_⟩
    · simpa [Word.len,extend] using (fp f).1
    · exact (fp f).2

end CarryInheritance.Recognition
