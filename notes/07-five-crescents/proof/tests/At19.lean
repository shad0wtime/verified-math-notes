import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool19 : List Nat := [0,1,2,3,6,7,8,14,15,23,31,32,40,48,54,55,56,57,60,61,62,63]
theorem poolOk19 : poolAt ⟨-7,-3,29⟩ = pool19 := by decide +kernel
theorem scanOk19 : scan pool19 5 0 0 = true := by decide +kernel
#print axioms scanOk19
end Crescents
