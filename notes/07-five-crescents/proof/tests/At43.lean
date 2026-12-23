import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool43 : List Nat := [0,1,2,3,4,6,7,8,9,10,15,23,24,32,40,48,49,56,57,61,62,63]
theorem poolOk43 : poolAt ⟨25,19,29⟩ = pool43 := by decide +kernel
theorem scanOk43 : scan pool43 5 0 0 = true := by decide +kernel
#print axioms scanOk43
end Crescents
