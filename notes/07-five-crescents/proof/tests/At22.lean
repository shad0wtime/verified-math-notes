import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool22 : List Nat := [0,1,2,6,7,15,23,31,32,40,48,49,53,54,55,56,57,59,60,61,62,63]
theorem poolOk22 : poolAt ⟨-5,-27,29⟩ = pool22 := by decide +kernel
theorem scanOk22 : scan pool22 5 0 0 = true := by decide +kernel
#print axioms scanOk22
end Crescents
