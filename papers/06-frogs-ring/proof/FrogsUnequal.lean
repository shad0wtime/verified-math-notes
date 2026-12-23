import FrogsRing
set_option linter.unusedSimpArgs false
/-! Exact labelled length spectra when the two populations differ by one.
This uses the same stone-by-stone literal rules as the balanced theorem. -/
namespace FrogsRing
open Tile Frog

def initPQ (p q : Nat) : Word := List.replicate p W ++ [H] ++ List.replicate q B
def goalPQ (p q : Nat) : Word := List.replicate q B ++ [H] ++ List.replicate p W
def goodPQ (p q : Nat) (s : Word) : Prop := s.count W = p ∧ s.count B = q ∧ s.count H=1

theorem move_scorePQ {x y a b p q} (e : Move x y a b) (g : goodPQ p q x) :
    score y + (p+1)*a + (q+1)*b = score x + 1 := by
  rcases g with ⟨hw,hb,hh⟩
  cases e with
  | inside u v z =>
    cases z <;> simp [score_append, score, List.count_cons, Nat.add_mul, Nat.mul_add] <;> omega
  | _ =>
    simp [score_append, score, List.count_cons, Nat.mul_add, Nat.add_mul] at * <;> omega

theorem walk_scorePQ {x y t a b p q} (e : Walk t a b x y) (g : goodPQ p q x) :
    score y + (p+1)*a+(q+1)*b = score x + t := by
  induction e with
  | nil => simp
  | snoc w m ih =>
    obtain ⟨hw,hb,hh⟩ := g
    have h := move_scorePQ m ⟨(walk_counts w W).symm.trans hw,
       (walk_counts w B).symm.trans hb, (walk_counts w H).symm.trans hh⟩
    specialize ih ⟨hw,hb,hh⟩; simp only [Nat.mul_add] at *; omega

theorem length_from_wrapsPQ {p q t a b} (e : Walk t a b (initPQ p q) (goalPQ p q)) :
    t = p*q+p+q+(p+1)*a+(q+1)*b := by
  have good : goodPQ p q (initPQ p q) := by simp [goodPQ,initPQ,count_rep]
  have h := walk_scorePQ e good
  simp [initPQ,goalPQ,score_append,score_rep,count_rep,score,List.count_cons,
         Nat.mul_add,Nat.mul_comm] at h
  simp only [Nat.add_mul,Nat.one_mul] at *; omega

def startPQ (p q : Nat) : Stones := (wOrd p 0).map white ++ [hole] ++ (bOrd q 0).map black
def finishPQ (p q k l : Nat) : Stones := (bOrd q l).map black ++ [hole] ++ (wOrd p k).map white
def attainablePQ (p q k l t : Nat) := ∃ a b, TaggedWalk t a b (startPQ p q) (finishPQ p q k l)

theorem TaggedWalk.ordersPQ {n m t a b x y u v} (p : TaggedWalk t a b x y)
    (hn : 0<n) (hm : 0<m) (fw fb : Nat → Nat)
    (hx : (whites x).reverse = (orbit n u).map fw)
    (hy : blacks x = (orbit m v).map fb) :
    (whites y).reverse = (orbit n (u+a)).map fw ∧ blacks y = (orbit m (v+b)).map fb := by
  induction p with
  | nil => simpa using And.intro hx hy
  | snoc p e ih =>
    obtain ⟨a,b⟩ := ih hx hy
    obtain ⟨c,d⟩ := e.orders
    obtain ⟨cw,cb⟩ := e.flags
    rw [a,turn_orbit hn cw] at c
    rw [b,turn_orbit hm cb] at d
    simpa [Nat.add_assoc] using And.intro c d

@[simp] theorem shape_startPQ (p q) : shape (startPQ p q)=initPQ p q := by
  simp only [startPQ,shape,List.map_append,shade_whites,shade_blacks,length_wOrd,length_bOrd,
             initPQ,show [hole].map shade=[H] from rfl]
@[simp] theorem shape_finishPQ (p q k l) : shape (finishPQ p q k l)=goalPQ p q := by
  simp only [finishPQ,shape,List.map_append,shade_whites,shade_blacks,length_wOrd,length_bOrd,
             goalPQ,show [hole].map shade=[H] from rfl]
@[simp] theorem whites_startPQ (p q) : whites (startPQ p q)=wOrd p 0 := by
  simp only [startPQ,whites,List.filterMap_append,white_white,white_black,
       show [hole].filterMap whiteID=[] from rfl,List.append_nil]
@[simp] theorem whites_finishPQ (p q k l) : whites (finishPQ p q k l)=wOrd p k := by
  simp only [finishPQ,whites,List.filterMap_append,white_white,white_black,
       show [hole].filterMap whiteID=[] from rfl,List.nil_append]
@[simp] theorem blacks_startPQ (p q) : blacks (startPQ p q)=bOrd q 0 := by
  simp only [startPQ,blacks,List.filterMap_append,black_white,black_black,
       show [hole].filterMap blackID=[] from rfl,List.nil_append]
@[simp] theorem blacks_finishPQ (p q k l) : blacks (finishPQ p q k l)=bOrd q l := by
  simp only [finishPQ,blacks,List.filterMap_append,black_white,black_black,
       show [hole].filterMap blackID=[] from rfl,List.append_nil]
theorem start_ordersPQ {t a b p q f} (e : TaggedWalk t a b (startPQ p q) f) (hp : 0<p) (hq : 0<q) :
    whites f = wOrd p a ∧ blacks f = bOrd q b := by
  obtain ⟨w,b⟩ := e.ordersPQ (u:=0) (v:=0) hp hq (fun i => p-1-i) id (by simp [wOrd]) (by simp [bOrd])
  exact ⟨by simpa [wOrd] using congrArg List.reverse w, by simpa [bOrd] using b⟩

theorem labelled_iff_shadowPQ {p q k l t} (hp : 0<p) (hq : 0<q) :
    attainablePQ p q k l t ↔
      ∃ a b, Walk t a b (initPQ p q) (goalPQ p q) ∧ a%p=k%p ∧ b%q=l%q := by
  constructor
  · rintro ⟨a,b,e⟩
    obtain ⟨h,j⟩ := start_ordersPQ e hp hq
    rw [whites_finishPQ] at h; rw [blacks_finishPQ] at j
    exact ⟨a,b,by simpa using e.erase,wOrd_inj_mod hp h.symm,bOrd_inj_mod hq j.symm⟩
  · rintro ⟨a,b,e,h,j⟩
    obtain ⟨y,g,hy⟩ := e.lift (shape_startPQ p q)
    obtain ⟨yw,yb⟩ := start_ordersPQ g hp hq
    have fy : y = finishPQ p q k l := by
      apply stones_ext
      · simpa using hy
      · simp only [whites_finishPQ,yw,wOrd,orbit_congr h]
      · simp only [blacks_finishPQ,yb,bOrd,orbit_congr j]
    exact ⟨a,b,fy ▸ g⟩

@[simp] theorem mir_nil : mir []=[] := rfl

theorem Move.mirror {x y a b} (e : Move x y a b) : Move (mir x) (mir y) b a := by
  cases e with
  | inside f g z => simpa [List.append_assoc] using Move.inside (mir g) (mir f) z.mirror
  | ws m => simpa [mir_cons,swap,List.append_assoc] using Move.bs (mir m)
  | wj₁ m => simpa [mir_cons,swap,List.append_assoc] using Move.bj₂ (mir m)
  | wj₂ m => simpa [mir_cons,swap,List.append_assoc] using Move.bj₁ (mir m)
  | bs m => simpa [mir_cons,swap,List.append_assoc] using Move.ws (mir m)
  | bj₁ m => simpa [mir_cons,swap,List.append_assoc] using Move.wj₂ (mir m)
  | bj₂ m => simpa [mir_cons,swap,List.append_assoc] using Move.wj₁ (mir m)
theorem Walk.mirror {x y t a b} (e : Walk t a b x y) : Walk t b a (mir x) (mir y) := by
  induction e with
  | nil => exact .nil _
  | snoc w m ih => exact ih.snoc m.mirror
theorem R.mirror {a b x y} (e : R a b x y) : R b a (mir x) (mir y) := by
  obtain ⟨t,g⟩ := e; exact ⟨t,g.mirror⟩

/-- Alternating middle with one extra leading white. -/
def center (n : Nat) := W::H::alt W B n
theorem near_in (n : Nat) : Linear (initPQ (n+1) n) (center n) := by
  have a := (half n).mirror
  have h : Linear (init n) (H::alt W B n) := by
    simpa only [init,mir_append,mir_cons,mir_rep,mir_alt,swap,show mir [H]=[H] from rfl,
                List.append_assoc,List.singleton_append] using a
  simpa [center,init,initPQ,List.replicate_succ] using Linear.frame [W] [] h

theorem near_out (n : Nat) : Linear (center n) (goalPQ (n+1) n) := by
  have a := Linear.frame [W] [] (blackSweep n)
  have b := Linear.frame (alt W B n) [] (Linear.atom Atom.ws)
  have c := Linear.frame [] [W] (whiteSweep n)
  have d := Linear.frame [] [W] (half n).revTime
  have slide : W::(alt B W n ++ [H]) = alt W B n ++ [W,H] := by
    have y : W::alt B W n = alt W B n ++ [W] := by
      clear a b c d
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (fun s => W::B::s) ih
    simpa [List.append_assoc] using congrArg (· ++ [H]) y
  have e1 : Linear (center n) (alt W B n ++ [W,H]) := by
    simpa [center,slide] using a
  have e2 : Linear (alt W B n ++ [W,H]) ((alt W B n ++ [H]) ++ [W]) := by
    simpa [List.append_assoc] using b
  have e3 : Linear ((alt W B n ++ [H]) ++ [W]) ((H::alt B W n) ++ [W]) := by simpa using c
  have e4 : Linear ((H::alt B W n) ++ [W]) (goalPQ (n+1) n) := by
    simpa only [init,goalPQ,List.reverse_append,List.reverse_cons,List.reverse_replicate,alt_reverse,
      show [H].reverse=[H] from rfl,List.nil_append,List.replicate_succ' (a:=W),
      List.append_assoc,List.singleton_append,List.cons_append] using d
  exact ((e1.trans e2).trans e3).trans e4

theorem near_white (m : Nat) : R 1 0 (center (m+1)) (center (m+1)) := by
  let v := alt W B m
  have a := (Linear.frame [] (alt W B (m+1)) (Linear.atom Atom.ws)).realize
  have b := R.one (Move.wj₁ (W::v))
  have c := (Linear.frame [W,W] [B] (whiteSweep m)).realize
  have d := (Linear.frame [W] (alt B W m ++ [B]) (Linear.atom Atom.ws)).realize
  have x : R 0 0 (center (m+1)) (H::(W::v ++ [W,B])) := by
    simpa [center,alt_snoc W B m,v] using a
  have z : R 0 0 ([W,W] ++ (H::alt B W m) ++ [B]) (center (m+1)) := by
    simpa only [center,List.singleton_append,List.cons_append,List.nil_append,alt_shift] using d
  exact ((x.join b).join (by simpa [v,List.append_assoc] using c)).join z

theorem near_black (m : Nat) : R 0 1 (center (m+1)) (center (m+1)) := by
  have a := (Linear.frame [W] [] (blackSweep (m+1))).realize
  have b := R.one (Move.bj₂ (W::alt B W m))
  have x : R 0 0 (center (m+1)) (W::B::(W::alt B W m)++[H]) := by
    simpa [center,alt] using a
  have y := x.join b
  simpa only [List.cons_append,alt_shift,center,Nat.zero_add] using y

theorem near_all {p q} (hp : 0<p) (hq : 0<q) (near : p=q+1 ∨ q=p+1) (a b) :
    R a b (initPQ p q) (goalPQ p q) := by
  have major : ∀ m a b, R a b (initPQ (m+1+1) (m+1)) (goalPQ (m+1+1) (m+1)) := by
    intro m a b
    simpa using ((((near_in (m+1)).realize.join ((near_white m).repeat a)).join
       ((near_black m).repeat b)).join (near_out (m+1)).realize)
  rcases near with e|e
  · subst p; cases q with
    | zero => omega
    | succ m => exact major m a b
  · subst q; cases p with
    | zero => omega
    | succ m =>
      simpa only [initPQ,goalPQ,mir_append,mir_rep,swap,show mir [H]=[H] from rfl,
                  List.append_assoc] using (major m b a).mirror

theorem expandPQ (p q k l a b) :
    p*q+p+q+(p+1)*(k+p*a)+(q+1)*(l+q*b) =
    p*q+p+q+(p+1)*k+(q+1)*l+p*(p+1)*a+q*(q+1)*b := by
  rw [Nat.mul_add (p+1),Nat.mul_add (q+1)]; ac_rfl

/-- Exact two-generator spectrum for both signs of a population difference
of one. No congruence-only relaxation of the additive semigroup. -/
theorem near_spectrum {p q k l t} (hp : 0<p) (hq : 0<q) (hk : k<p) (hl : l<q)
    (near : p=q+1 ∨ q=p+1) :
    attainablePQ p q k l t ↔ ∃ a b : Nat,
       t=p*q+p+q+(p+1)*k+(q+1)*l+p*(p+1)*a+q*(q+1)*b := by
  rw [labelled_iff_shadowPQ hp hq]; constructor
  · rintro ⟨a,b,e,ha,hb⟩
    refine ⟨a/p,b/q,?_⟩
    rw [Nat.mod_eq_of_lt hk] at ha; rw [Nat.mod_eq_of_lt hl] at hb
    have xa : k+p*(a/p)=a := by simpa only [ha] using Nat.mod_add_div a p
    have xb : l+q*(b/q)=b := by simpa only [hb] using Nat.mod_add_div b q
    calc t = _ := length_from_wrapsPQ e
         _ = _ := by simpa only [xa,xb] using expandPQ p q k l (a/p) (b/q)
  · rintro ⟨a,b,ht⟩
    obtain ⟨u,e⟩ := near_all hp hq near (k+p*a) (l+q*b)
    have eqt : u=t := by rw [ht,length_from_wrapsPQ e]; exact expandPQ p q k l a b
    exact ⟨_,_,eqt ▸ e,by simp,by simp⟩

#print axioms near_spectrum
end FrogsRing


