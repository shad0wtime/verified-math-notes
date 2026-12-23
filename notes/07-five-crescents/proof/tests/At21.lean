import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool21 : List Nat := [0,1,2,3,4,5,6,7,8,9,14,15,23,31,39,40,48,56,57,61,62,63]
theorem poolOk21 : poolAt ⟨-1,5,5⟩ = pool21 := by decide +kernel
theorem scanOk21 : scan pool21 5 0 0 = true := by decide +kernel
#print axioms scanOk21
end Crescents
