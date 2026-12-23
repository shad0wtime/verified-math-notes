import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool29 : List Nat := [0,1,2,3,4,6,7,8,9,10,14,15,23,31,32,40,48,56,57,61,62,63]
theorem poolOk29 : poolAt ⟨5,27,29⟩ = pool29 := by decide +kernel
theorem scanOk29 : scan pool29 5 0 0 = true := by decide +kernel
#print axioms scanOk29
end Crescents
