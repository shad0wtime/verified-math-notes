import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool25 : List Nat := [0,1,2,6,7,15,23,32,40,48,49,53,54,55,56,57,58,59,60,61,62,63]
theorem poolOk25 : poolAt ⟨0,-1,1⟩ = pool25 := by decide +kernel
theorem scanOk25 : scan pool25 5 0 0 = true := by decide +kernel
#print axioms scanOk25
end Crescents
