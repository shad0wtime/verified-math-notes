import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool31 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,14,15,23,31,32,40,48,56,57,62,63]
theorem poolOk31 : poolAt ⟨1,5,5⟩ = pool31 := by decide +kernel
theorem scanOk31 : scan pool31 5 0 0 = true := by decide +kernel
#print axioms scanOk31
end Crescents
