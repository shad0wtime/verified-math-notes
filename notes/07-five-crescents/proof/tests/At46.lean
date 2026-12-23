import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool46 : List Nat := [0,1,2,3,7,8,15,16,24,32,40,41,48,49,54,55,56,57,60,61,62,63]
theorem poolOk46 : poolAt ⟨5,-3,5⟩ = pool46 := by decide +kernel
theorem scanOk46 : scan pool46 5 0 0 = true := by decide +kernel
#print axioms scanOk46
end Crescents
