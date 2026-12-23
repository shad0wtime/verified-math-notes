import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool17 : List Nat := [0,1,2,6,7,8,14,15,23,31,32,40,48,54,55,56,57,59,60,61,62,63]
theorem poolOk17 : poolAt ⟨-11,-13,29⟩ = pool17 := by decide +kernel
theorem scanOk17 : scan pool17 5 0 0 = true := by decide +kernel
#print axioms scanOk17
end Crescents
