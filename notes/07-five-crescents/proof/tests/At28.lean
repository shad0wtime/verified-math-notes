import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool28 : List Nat := [0,1,2,3,6,7,8,15,23,31,32,40,48,49,54,55,56,57,60,61,62,63]
theorem poolOk28 : poolAt ⟨3,-7,29⟩ = pool28 := by decide +kernel
theorem scanOk28 : scan pool28 5 0 0 = true := by decide +kernel
#print axioms scanOk28
end Crescents
