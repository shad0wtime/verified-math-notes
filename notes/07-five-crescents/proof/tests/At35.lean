import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool35 : List Nat := [0,1,2,3,6,7,8,15,23,24,32,40,48,49,54,55,56,57,60,61,62,63]
theorem poolOk35 : poolAt ⟨13,-11,29⟩ = pool35 := by decide +kernel
theorem scanOk35 : scan pool35 5 0 0 = true := by decide +kernel
#print axioms scanOk35
end Crescents
