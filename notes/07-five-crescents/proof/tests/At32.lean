import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool32 : List Nat := [0,1,2,3,6,7,8,9,15,23,31,32,40,48,49,55,56,57,60,61,62,63]
theorem poolOk32 : poolAt ⟨7,3,29⟩ = pool32 := by decide +kernel
theorem scanOk32 : scan pool32 5 0 0 = true := by decide +kernel
#print axioms scanOk32
end Crescents
