import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool2 : List Nat := [0,1,2,6,7,8,14,15,23,31,39,40,47,48,54,55,56,59,60,61,62,63]
theorem poolOk2 : poolAt ⟨-5,-1,5⟩ = pool2 := by decide +kernel
theorem scanOk2 : scan pool2 5 0 0 = true := by decide +kernel
#print axioms scanOk2
end Crescents
