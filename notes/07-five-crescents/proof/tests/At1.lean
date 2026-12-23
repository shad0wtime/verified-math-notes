import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool1 : List Nat := [0,1,2,6,7,14,15,23,31,39,40,47,48,53,54,55,56,59,60,61,62,63]
theorem poolOk1 : poolAt ⟨-5,-3,5⟩ = pool1 := by decide +kernel
theorem scanOk1 : scan pool1 5 0 0 = true := by decide +kernel
#print axioms scanOk1
end Crescents
