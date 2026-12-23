import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool9 : List Nat := [0,1,2,3,6,7,8,9,14,15,22,23,31,39,40,48,55,56,60,61,62,63]
theorem poolOk9 : poolAt ⟨-23,15,29⟩ = pool9 := by decide +kernel
theorem scanOk9 : scan pool9 5 0 0 = true := by decide +kernel
#print axioms scanOk9
end Crescents
