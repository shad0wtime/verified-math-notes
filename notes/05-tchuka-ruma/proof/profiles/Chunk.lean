import Packed
namespace Sowing.Packed

def rowOK (a b : Graph) (t : MapTable) (q : Nat) : Bool :=
  allBelow (fun h => cellOK a b t q h) t.hands

/-- A locally replayable group of certificate rows. -/
def Region (a b : Graph) (t : MapTable) (lo hi : Nat) : Prop :=
  ∀ q, lo ≤ q → q < hi → rowOK a b t q = true

theorem mkRegion {a b t lo hi}
  (ok : allBelow (fun i => rowOK a b t (lo+i)) (hi-lo) = true) : Region a b t lo hi := by
  intro q hlo hhi
  have hv := allBelow_spec ok (i:=q-lo) (by omega)
  have e : lo+(q-lo)=q := by omega
  rwa [e] at hv

theorem joinRegion {a b t lo mid hi}
  (l : Region a b t lo mid) (r : Region a b t mid hi) : Region a b t lo hi := by
  intro q hq hq'; by_cases h : q < mid
  · exact l q hq h
  · exact r q (by omega) hq'

theorem allBelow_intro {f n} (h : ∀ q, q<n → f q=true) : allBelow f n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true]
    exact ⟨h n (by omega),ih (fun q hq => h q (by omega))⟩

theorem tableFromRegion {a b t} (h : Region a b t 0 t.size) : tableOK a b t = true :=
  allBelow_intro (fun q hq => h q (by omega) hq)

def readEdges (sb mask : Nat) (edges : Nat → Nat) (i : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | d+1 =>
    let x := edges (i+d)
    (x >>> sb,x &&& mask)::readEdges sb mask edges i d

def sparseGraph (n db sb : Nat) (rows edges : Nat → Nat) (q : Nat) : Node :=
  if q<n then
    let z:=rows q
    ⟨z%2==1,readEdges sb (2^sb-1) edges (z >>> (1+db)) ((z >>> 1) &&& (2^db-1))⟩
  else ⟨false,[]⟩

end Sowing.Packed
