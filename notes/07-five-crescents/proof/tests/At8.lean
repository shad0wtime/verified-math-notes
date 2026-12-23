import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool8 : List Nat := [0,1,2,6,7,14,15,23,31,39,40,48,53,54,55,56,57,59,60,61,62,63]
theorem poolOk8 : poolAt ⟨-25,-19,29⟩ = pool8 := by decide +kernel
theorem scanOk8 : scan pool8 5 0 0 = true := by decide +kernel
#print axioms scanOk8
end Crescents
