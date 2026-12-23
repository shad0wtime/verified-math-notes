import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool7 : List Nat := [0,1,2,3,6,7,8,14,15,22,23,31,39,40,48,54,55,56,60,61,62,63]
theorem poolOk7 : poolAt ⟨-27,5,29⟩ = pool7 := by decide +kernel
theorem scanOk7 : scan pool7 5 0 0 = true := by decide +kernel
#print axioms scanOk7
end Crescents
