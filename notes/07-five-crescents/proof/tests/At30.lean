import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool30 : List Nat := [0,1,2,6,7,15,23,24,32,40,48,49,54,55,56,57,58,59,60,61,62,63]
theorem poolOk30 : poolAt ⟨1,-5,5⟩ = pool30 := by decide +kernel
theorem scanOk30 : scan pool30 5 0 0 = true := by decide +kernel
#print axioms scanOk30
end Crescents
