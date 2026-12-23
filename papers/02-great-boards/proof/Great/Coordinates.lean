import Great.Drawing
namespace Great.Coordinates
/- An integer-coordinate realization of the labelled diagram. One outward
ring applies (x,y) ↦ (x−y,x+y), i.e. a 45° rotation and sqrt(2) scaling. -/
abbrev Point := Int × Int
def quarter (p : Point) : Point := (-p.2,p.1)
def widen (p : Point) : Point := (p.1-p.2,p.1+p.2)
def twice (p : Point) : Point := (2*p.1,2*p.2)
def sum (p q : Point) : Point := (p.1+q.1,p.2+q.2)
def neg (p : Point) : Point := (-p.1,-p.2)
def direction (j : Nat) : Point :=
  match j%4 with | 0 => (1,0) | 1 => (0,1) | 2 => (-1,0) | _ => (0,-1)
def point : Nat → Nat → Point
  | 0,j => direction j
  | r+1,j => widen (point r j)
def normSq (p : Point) : Int := p.1*p.1+p.2*p.2

theorem period {j i : Nat} (h:j%4=i%4) (r : Nat) : point r j=point r i := by
  induction r with
  | zero => simp [point,direction,h]
  | succ r ih => simp [point,ih]
theorem turnW (p : Point) : widen (quarter p)=quarter (widen p) := by
  apply Prod.ext <;> simp [widen,quarter] <;> omega
theorem turns (r j : Nat) : point r (j+1)=quarter (point r j) := by
  induction r with
  | zero =>
    have E : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
    rcases E with h|h|h|h
    · have d : (j+1)%4=1 := by omega
      simp [point,direction,quarter,h,d]
    · have d : (j+1)%4=2 := by omega
      simp [point,direction,quarter,h,d]
    · have d : (j+1)%4=3 := by omega
      simp [point,direction,quarter,h,d]
    · have d : (j+1)%4=0 := by omega
      simp [point,direction,quarter,h,d]
  | succ r ih => simp only [point,ih,turnW]
theorem W2 (p : Point) : widen (widen p)=twice (quarter p) := by
  apply Prod.ext <;> simp [widen,twice,quarter] <;> omega
theorem radial_doubles (r j : Nat) : point (r+2) (j+3)=twice (point r j) := by
  simp only [point,W2,←turns]
  rw [period (j:=(j+3+1)) (i:=j) (by omega)]
theorem radial_second_double (r j : Nat) : point (r+4) (j+2)=twice (twice (point r j)) := by
  have e := radial_doubles (r+2) (j+3)
  have a : point (r+4) (j+2) = point (r+2+2) (j+3+3) := period (by omega) _
  exact a.trans (e.trans (congrArg twice (radial_doubles r j)))
theorem side_midpoint (r j : Nat) :
    sum (point (r+1) j) (point (r+1) (j+1)) = twice (point r (j+1)) := by
  simp only [point,turns]; apply Prod.ext <;> simp [sum,widen,twice,quarter] <;> omega
theorem across_opposite (r j : Nat) : point r (j+2)=neg (point r j) := by
  change point r ((j+1)+1) = _
  rw [turns,turns]; rfl
theorem norm_widen (p : Point) : normSq (widen p)=2*normSq p := by
  unfold normSq widen; dsimp; grind
theorem norm_ring (r j : Nat) : normSq (point r j)=2^r := by
  induction r with
  | zero =>
    have E : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
    rcases E with h|h|h|h <;> simp [point,direction,h,normSq]
  | succ r ih => rw [point,norm_widen,ih,Int.pow_succ]; apply Int.mul_comm

end Great.Coordinates
