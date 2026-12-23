import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool36 : List Nat := [0,1,2,3,4,6,7,8,9,10,15,23,31,32,40,48,49,56,57,61,62,63]
theorem poolOk36 : poolAt ⟨15,23,29⟩ = pool36 := by decide +kernel
theorem scanOk36 : scan pool36 5 0 0 = true := by decide +kernel
#print axioms scanOk36
end Crescents
