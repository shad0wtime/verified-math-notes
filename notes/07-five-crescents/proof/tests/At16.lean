import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool16 : List Nat := [0,1,2,3,6,7,8,9,14,15,23,31,39,40,48,55,56,57,60,61,62,63]
theorem poolOk16 : poolAt ⟨-13,11,29⟩ = pool16 := by decide +kernel
theorem scanOk16 : scan pool16 5 0 0 = true := by decide +kernel
#print axioms scanOk16
end Crescents
