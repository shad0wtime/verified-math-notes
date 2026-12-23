import Great.KB5
import Great.KB6
import Great.KB7
import Great.KB8
import Great.KB9
import Great.KB10
import Great.KB11
import Great.KB12
import Great.KB13
import Great.KB14
import Great.KShell
import Great.KClear
import Great.Growth
import Great.Drawing
namespace Great

private theorem baseKernel {n : Nat} (hl : 5 ≤ n) (hu : n ≤ 14) : Universal (board n) := by
  have E : n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 := by omega
  rcases E with h|h|h|h|h|h|h|h|h|h <;> subst n
  · exact KB5
  · exact KB6
  · exact KB7
  · exact KB8
  · exact KB9
  · exact KB10
  · exact KB11
  · exact KB12
  · exact KB13
  · exact KB14

/-- Every Great board with 21 or more holes is universal. No compiler oracle
is used: every finite witness reduces to its claimed endpoint in the kernel. -/
theorem greatUniversal (n : Nat) (h : 5 ≤ n) : Universal (board n) :=
  generalizeTen (fun _ hl hu => baseKernel hl hu) KShell (fun _ hj => neutralK hj) n h

/-- Explicit endpoint statement using successive positions on the drawn sides
and diameters, not an unchecked relation used by the witness generator. -/
theorem greatUniversalOnDrawing {n s t : Nat} (h : 5 ≤ n) (hs : s ≤ 4*n) (ht : t ≤ 4*n) :
    DrawnPlay (board n) (vacancy (board n) s) (peg t) :=
  (greatUniversal n h s t ((inBoard ..).mpr (by omega)) ((inBoard ..).mpr (by omega))).on_drawing

#print axioms greatUniversal
#print axioms greatUniversalOnDrawing
end Great
