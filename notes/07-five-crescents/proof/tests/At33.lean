import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool33 : List Nat := [0,1,2,6,7,8,15,23,24,32,40,48,49,54,55,56,57,59,60,61,62,63]
theorem poolOk33 : poolAt ⟨9,-21,29⟩ = pool33 := by decide +kernel
theorem scanOk33 : scan pool33 5 0 0 = true := by decide +kernel
#print axioms scanOk33
end Crescents
