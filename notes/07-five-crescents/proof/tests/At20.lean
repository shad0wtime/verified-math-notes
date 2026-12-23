import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool20 : List Nat := [0,1,6,7,15,23,31,32,40,48,49,53,54,55,56,57,58,59,60,61,62,63]
theorem poolOk20 : poolAt ⟨-1,-5,5⟩ = pool20 := by decide +kernel
theorem scanOk20 : scan pool20 5 0 0 = true := by decide +kernel
#print axioms scanOk20
end Crescents
