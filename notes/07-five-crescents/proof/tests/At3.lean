import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool3 : List Nat := [0,1,2,6,7,8,14,15,22,23,31,39,40,47,48,54,55,56,60,61,62,63]
theorem poolOk3 : poolAt ⟨-1,0,1⟩ = pool3 := by decide +kernel
theorem scanOk3 : scan pool3 5 0 0 = true := by decide +kernel
#print axioms scanOk3
end Crescents
