import Examples
namespace Crescents
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
def full : Nat := 2^64-1
/-- Integer truth table of queen attack masks. Checked against ordinary queen moves below. -/
def att (i : Nat) : Nat := (1043378965610212287726141970685009262523211046033524357791543632973123179723985679179129655932326054930907421421236142049330609281659466645970978689208747204001531052592971361688873701965046818837009051230287096089878509365703463272747622414276290561577568501871316402806951469529355284284534942806961496550376110666080338444173230806031833658546600541754190785720881705819031755579902200877049817838657933518831688404357668265362085861105788431593728067880062388423479183482557314416869842739515051634963002318340363425138262673427647171559334442049343157694238302689264384630516717458807859250959641390463406538163721875404718206735302139040963238998827577908669084576136981044380593232049971960134750893783118309399037120406806234387077884316955129232858051785131501903550376489210504886495804936462715846469388401171549562997501224971903726501232940965498842505051604008893045251689699302853684919620105937371844350104891616145351671757914116784390054149092630897488462636367797619690476079511261696800231762042314772747824704537096707303250633750521865305931016197973406504113684173736099889337713351844536169495992381639000445560610946328710117028910709864032242476773522817137739095793774779834388974040148011427144647856948223 >>> (64*i)) &&& full
theorem att_spec : ∀ i j : Fin 64, (att i.val).testBit j.val = queen i.val j.val := by decide +kernel
def markMask (l : List Nat) := l.foldl (fun m i => m ||| (1 <<< i)) 0
def hitMask (l : List Nat) (m : Nat := 0) := l.foldl (fun n i => n ||| att i) m
def InsMask (l : List Nat) (m : Nat) := l.foldl (fun n i => n ||| (1 <<< i)) m
def listedMask (m : Nat) : Bool := ((copies ++ orbit winner).map markMask).contains m
def scan : (pool : List Nat) → (k : Nat) → (marks hits : Nat) → Bool
  | _, 0, m, h => ((h &&& full) != full) || listedMask m
  | [], _+1, _, _ => true
  | i::is, k+1, m, h => scan is k (m ||| (1 <<< i)) (h ||| att i) && scan is (k+1) m h

/-- The checker is universal over all k-element sublists, not a sample. -/
theorem scan_sound {pool Q : List Nat} (HQ : Q.Sublist pool) (m h : Nat)
    (hs : scan pool Q.length m h = true) (hdom : (hitMask Q h &&& full)=full) :
    listedMask (InsMask Q m) = true := by
  induction HQ generalizing m h with
  | slnil =>
    change h &&& full = full at hdom
    simpa [scan,InsMask,hdom] using hs
  | @cons l₁ l₂ i HQ ih =>
    cases l₁ with
    | nil =>
      change h &&& full = full at hdom
      simpa [scan,InsMask,hdom] using hs
    | cons j js =>
      apply ih m h _ hdom
      simpa [scan] using (Bool.and_eq_true_iff.mp (by simpa only [List.length_cons,scan] using hs)).2
  | @cons_cons l₁ l₂ i HQ ih =>
    apply ih (m ||| (1 <<< i)) (h ||| att i)
    · exact (Bool.and_eq_true_iff.mp (by simpa only [List.length_cons,scan] using hs)).1
    · exact hdom

structure LL where
  a : Int
  b : Int
  z : Int
  deriving DecidableEq, BEq, Repr
structure Vtx where
  h : Int
  k : Int
  d : Int
  deriving DecidableEq, BEq, Repr

def xi (i : Nat) : Int := 2*(i%8 : Nat)-7
def yi (i : Nat) : Int := 2*(i/8 : Nat)-7

def bounds : List LL := [⟨1,0,-1⟩,⟨1,0,1⟩,⟨0,1,-1⟩,⟨0,1,1⟩]
def normals : List LL := [⟨1,0,8⟩,⟨0,1,8⟩,⟨2,5,36⟩,⟨5,-2,36⟩]
def allLines := bounds ++ ((List.range 64).flatMap fun i => normals.flatMap fun n =>
    [⟨n.a,n.b,n.a*xi i+n.b*yi i+n.z⟩,⟨n.a,n.b,n.a*xi i+n.b*yi i-n.z⟩] : List LL)
def relevant (l : LL) : Bool := decide (l.z.natAbs ≤ l.a.natAbs+l.b.natAbs)
def lines := (allLines.filter (fun l => relevant l)).eraseDups
def normV (h k d : Int) : Vtx :=
  let g : Int := Int.ofNat (Nat.gcd h.natAbs (Nat.gcd k.natAbs d.natAbs))
  let g := if d < 0 then -g else g
  ⟨h/g,k/g,d/g⟩
def intersection (l m : LL) : Option Vtx := Id.run do
  let d := l.a*m.b-l.b*m.a
  let h := l.z*m.b-l.b*m.z
  let k := l.a*m.z-l.z*m.a
  if d=0 || d.natAbs<h.natAbs || d.natAbs<k.natAbs then return none
  return some (normV h k d)
def verts := (lines.flatMap fun l => lines.filterMap (intersection l)).eraseDups
def permitted (v : Vtx) (i : Nat) : Bool := normals.any fun n =>
  decide ((n.z*v.d).natAbs ≤ (n.a*(v.d*xi i-v.h)+n.b*(v.d*yi i-v.k)).natAbs)
def poolAt (v : Vtx) := (List.range 64).filter (permitted v)

def listed : List Vtx := [⟨-1,-1,1⟩,⟨-5,-3,5⟩,⟨-5,-1,5⟩,⟨-1,0,1⟩,⟨-5,1,5⟩,⟨-5,3,5⟩,⟨-1,1,1⟩,⟨-27,5,29⟩,⟨-25,-19,29⟩,⟨-23,15,29⟩,⟨-21,-9,29⟩,⟨-19,25,29⟩,⟨-3,-5,5⟩,⟨-3,5,5⟩,⟨-17,1,29⟩,⟨-15,-23,29⟩,⟨-13,11,29⟩,⟨-11,-13,29⟩,⟨-9,21,29⟩,⟨-7,-3,29⟩,⟨-1,-5,5⟩,⟨-1,5,5⟩,⟨-5,-27,29⟩,⟨-3,7,29⟩,⟨-1,-17,29⟩,⟨0,-1,1⟩,⟨0,1,1⟩,⟨1,17,29⟩,⟨3,-7,29⟩,⟨5,27,29⟩,⟨1,-5,5⟩,⟨1,5,5⟩,⟨7,3,29⟩,⟨9,-21,29⟩,⟨11,13,29⟩,⟨13,-11,29⟩,⟨15,23,29⟩,⟨17,-1,29⟩,⟨3,-5,5⟩,⟨3,5,5⟩,⟨19,-25,29⟩,⟨21,9,29⟩,⟨23,-15,29⟩,⟨25,19,29⟩,⟨27,-5,29⟩,⟨1,-1,1⟩,⟨5,-3,5⟩,⟨5,-1,5⟩,⟨1,0,1⟩,⟨5,1,5⟩,⟨5,3,5⟩,⟨1,1,1⟩]
theorem enumerated : lines.length=20 ∧ verts.length=52 ∧ listed.length=52 ∧ (verts.all (fun v => listed.contains v))=true ∧ (listed.all (fun v => verts.contains v))=true := by decide +kernel
end Crescents
