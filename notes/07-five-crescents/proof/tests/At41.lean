import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool41 : List Nat := [0,1,2,3,4,6,7,8,9,15,23,24,32,40,48,49,55,56,57,61,62,63]
theorem poolOk41 : poolAt ⟨21,9,29⟩ = pool41 := by decide +kernel
theorem scanOk41 : scan pool41 5 0 0 = true := by decide +kernel
#print axioms scanOk41
end Crescents
