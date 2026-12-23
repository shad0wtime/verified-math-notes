import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool26 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,14,15,23,31,40,48,56,57,61,62,63]
theorem poolOk26 : poolAt ⟨0,1,1⟩ = pool26 := by decide +kernel
theorem scanOk26 : scan pool26 5 0 0 = true := by decide +kernel
#print axioms scanOk26
end Crescents
