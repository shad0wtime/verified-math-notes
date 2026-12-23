import Recognition

namespace CarryInheritance.Recognition
open SymmetricCarries

abbrev shift (f : Int → Int) (i : Int) : Int := f (i+1)

/-- Units-first indexing of a vector with two freshly added outside entries. -/
def extend (n H L : Int) (f : Int → Int) (j : Int) : Int :=
  if j=0 then L else if j=n+1 then H else f (j-1)

@[simp] theorem extend_zero (n H L : Int) (f : Int → Int) : extend n H L f 0=L := by
  simp [extend]
theorem extend_top {n H L : Int} {f : Int → Int} (hn : 0 ≤ n) :
    extend n H L f (n+1) = H := by simp [extend, show n+1 ≠ 0 by omega]
theorem extend_in {n H L i : Int} {f : Int → Int} (h0 : 0 ≤ i) (hn : i<n) :
    extend n H L f (i+1) = f i := by
  simp [extend, show i+1≠0 by omega, show i+1≠n+1 by omega]

/-- An ordinary grade-school segment with prescribed high outgoing and low
incoming carries. Unlike a complete numeral, its outside digits may vanish
and its two boundary carries need not be zero. -/
structure Seg (n k g hi lo : Int) (d c : Int → Int) : Prop where
  digits : ∀ j, 0 ≤ j → j<n → Digit g (d j)
  carries : ∀ j, 0 ≤ j → j≤n → Digit k (c j)
  first : c 0=lo
  last : c n=hi
  col : ∀ j, 0≤j → j<n → k*d (n-1-j)+c j=d j+g*c (j+1)

theorem seg_of_columns {n k g : Int} {d c : Int → Int}
    (s : Columns n k g d c) : Seg n k g 0 0 d c := by
  exact ⟨s.digits, fun j h₀ hn => ⟨(s.carries j h₀ hn).1,by have := (s.carries j h₀ hn).2;omega⟩,
    s.first_zero,s.final_zero,s.column⟩

theorem columns_of_seg {n k g : Int} {d c : Int → Int} (hn : 2≤n) (hk : 2≤k)
    (hkg : k<g) (d0 : 0<d 0) (dt : 0<d (n-1)) (s : Seg n k g 0 0 d c) :
    Columns n k g d c := by
  exact ⟨hn,hk,hkg,d0,dt,s.digits,s.first,s.last,
    fun j h₀ hN => ⟨(s.carries j h₀ hN).1,by have := (s.carries j h₀ hN).2;omega⟩,s.col⟩

/-- Peeling the outside columns is exact, including carry directions. -/
theorem peel {n k g hi lo : Int} {d c : Int → Int} (hn : 0≤n)
    (s : Seg (n+2) k g hi lo d c) :
    Seg n k g (c (n+1)) (c 1) (shift d) (shift c) ∧
    upperPair k g hi lo (c (n+1)) (c 1) (d (n+1)) (d 0) := by
  constructor
  · refine ⟨?_,?_,rfl,rfl,?_⟩
    · intro j h0 hN; exact s.digits (j+1) (by omega) (by omega)
    · intro j h0 hN; exact s.carries (j+1) (by omega) (by omega)
    · intro j h0 hN
      have col := s.col (j+1) (by omega) (by omega)
      simpa only [shift,show n+2-1-(j+1)=n-1-j+1 by omega] using col
  · constructor
    · have e := s.col 0 (by omega) (by omega)
      simpa only [s.first, show n+2-1-0=n+1 by omega,Int.zero_add] using e
    · have e := s.col (n+1) (by omega) (by omega)
      simpa only [show n+2-1-(n+1)=0 by omega,show n+1+1=n+2 by omega,s.last] using e

/-- Conversely an arbitrary legal interior with matching boundary carries and
the two outside column equations gives a legal enlarged segment. -/
theorem glue {n k g hi lo p q H L : Int} {d c : Int → Int}
    (hn : 0≤n) (hiok : Digit k hi) (look : Digit k lo)
    (hH : Digit g H) (hL : Digit g L) (pair : upperPair k g hi lo p q H L)
    (s : Seg n k g p q d c) :
    Seg (n+2) k g hi lo (extend n H L d) (extend (n+1) hi lo c) := by
  have hn' : 0≤n+1 := by omega
  refine ⟨?_,?_,by simp,?_,?_⟩
  · intro j j0 jN
    by_cases l : j=0
    · simpa [l] using hL
    by_cases h : j=n+1
    · simpa [h,extend_top hn] using hH
    have ii : 0≤j-1 ∧ j-1<n := by omega
    have := extend_in (H:=H) (L:=L) (f:=d) ii.1 ii.2
    rw [show j-1+1=j by omega] at this
    simpa [this] using s.digits (j-1) ii.1 ii.2
  · intro j j0 jN
    by_cases l : j=0
    · simpa [l] using look
    by_cases h : j=n+2
    · have E : extend (n+1) hi lo c (n+2) = hi := by
        simpa only [show n+1+1=n+2 by omega] using (extend_top (H:=hi) (L:=lo) (f:=c) hn')
      simpa [h,E] using hiok
    have ii : 0≤j-1 ∧ j-1<n+1 := by omega
    have E := extend_in (H:=hi) (L:=lo) (f:=c) ii.1 ii.2
    rw [show j-1+1=j by omega] at E
    simpa [E] using s.carries (j-1) ii.1 (by omega)
  · simpa only [show n+1+1=n+2 by omega] using (extend_top (H:=hi) (L:=lo) (f:=c) hn')
  · intro j j0 jN
    have bot : extend (n+1) hi lo c 1 = q := by
      simpa [s.first] using (extend_in (H:=hi) (L:=lo) (f:=c) (i:=0) (by omega) (by omega : (0:Int) < n+1))
    have top : extend (n+1) hi lo c (n+1) = p := by
      simpa [s.last] using (extend_in (H:=hi) (L:=lo) (f:=c) (i:=n) hn (by omega : n<n+1))
    have endc : extend (n+1) hi lo c (n+2)=hi := by
      simpa only [show n+1+1=n+2 by omega] using (extend_top (H:=hi) (L:=lo) (f:=c) hn')
    by_cases l : j=0
    · subst j
      simpa [show n+2-1=n+1 by omega,extend_top hn,bot] using pair.1
    by_cases h : j=n+1
    · subst j
      simpa [show n+2-1-(n+1)=0 by omega,show n+1+1=n+2 by omega,extend_top hn,top,endc] using pair.2
    have lo' : 0≤j-1 ∧ j-1<n := by omega
    have rev : 0≤n-j ∧ n-j<n := by omega
    have E := extend_in (H:=H) (L:=L) (f:=d) lo'.1 lo'.2
    have F := extend_in (H:=H) (L:=L) (f:=d) rev.1 rev.2
    have C := extend_in (H:=hi) (L:=lo) (f:=c) lo'.1 (by omega : j-1<n+1)
    have D := extend_in (H:=hi) (L:=lo) (f:=c) (i:=j) j0 (by omega : j<n+1)
    rw [show j-1+1=j by omega] at E C
    rw [show n+2-1-j=n-j+1 by omega,F,E,C,D]
    simpa [show n-1-(j-1)=n-j by omega] using s.col (j-1) lo'.1 lo'.2

/-- Replacing digit / carry functions by equal values on their finite
intervals changes nothing; off-interval values are deliberately irrelevant. -/
theorem seg_congr {n k g hi lo : Int} {d c d' c' : Int → Int}
    (hn : 0≤n) (s : Seg n k g hi lo d c)
    (hd : ∀j, 0≤j → j<n → d j=d' j) (hc : ∀j, 0≤j → j≤n → c j=c' j) :
    Seg n k g hi lo d' c' := by
  refine ⟨fun j h l => hd j h l ▸ s.digits j h l,
    fun j h l => hc j h l ▸ s.carries j h l,?_,?_,?_⟩
  · rw [← hc 0 (by omega) (by omega),s.first]
  · rw [← hc n hn (by omega),s.last]
  · intro j j0 jn
    rw [← hd (n-1-j) (by omega) (by omega),←hc j j0 (by omega),←hd j j0 jn,
        ←hc (j+1) (by omega) (by omega)]
    exact s.col j j0 jn

inductive Word where
  | empty
  | single (x : Int)
  | wrap (high : Int) (inner : Word) (low : Int)
deriving Repr, DecidableEq

def Word.len : Word → Nat
 | .empty => 0
 | .single _ => 1
 | .wrap _ w _ => w.len + 2

def Word.atD : Word → Int → Int
 | .empty => fun _ => 0
 | .single x => fun _ => x
 | .wrap h w l => extend w.len h l w.atD

def makeWord : (n : Nat) → (Int → Int) → Word
 | 0,_ => .empty
 | 1,d => .single (d 0)
 | n+2,d => .wrap (d (n+1 : Nat)) (makeWord n (shift d)) (d 0)

@[simp] theorem make_len (n : Nat) (d : Int → Int) : (makeWord n d).len=n := by
  match n with
  | 0 | 1 => rfl
  | n+2 => simp [makeWord,Word.len,make_len n]

theorem make_at (n : Nat) (d : Int → Int) (j : Int) (hj : 0≤j) (hN : j<n) :
    (makeWord n d).atD j=d j := by
  match n with
  | 0 => omega
  | 1 =>
    have e : j=0 := by omega
    simp [makeWord,Word.atD,e]
  | n+2 =>
    simp only [makeWord,Word.atD,make_len]
    by_cases l : j=0
    · simp [l]
    by_cases h : j=(n : Int)+1
    · simp [h,extend_top (show (0:Int)≤n by omega)]
    have i0 : 0≤j-1 := by omega
    have iN : j-1<(n : Int) := by omega
    have e := extend_in (H:=d (n+1 : Nat)) (L:=d 0) (f:=(makeWord n (shift d)).atD) i0 iN
    rw [show j-1+1=j by omega] at e
    rw [e,make_at n (shift d) _ i0 iN]
    simp [shift]

end CarryInheritance.Recognition
