import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool12 : List Nat := [0,1,6,7,14,15,23,31,32,40,48,53,54,55,56,57,58,59,60,61,62,63]
theorem poolOk12 : poolAt ⟨-3,-5,5⟩ = pool12 := by decide +kernel
theorem scanOk12 : scan pool12 5 0 0 = true := by decide +kernel
#print axioms scanOk12
end Crescents
