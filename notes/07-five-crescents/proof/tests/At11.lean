import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool11 : List Nat := [0,1,2,3,4,6,7,8,9,14,15,22,23,31,39,40,48,55,56,61,62,63]
theorem poolOk11 : poolAt ⟨-19,25,29⟩ = pool11 := by decide +kernel
theorem scanOk11 : scan pool11 5 0 0 = true := by decide +kernel
#print axioms scanOk11
end Crescents
