import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool24 : List Nat := [0,1,2,6,7,8,15,23,31,32,40,48,49,54,55,56,57,59,60,61,62,63]
theorem poolOk24 : poolAt ⟨-1,-17,29⟩ = pool24 := by decide +kernel
theorem scanOk24 : scan pool24 5 0 0 = true := by decide +kernel
#print axioms scanOk24
end Crescents
