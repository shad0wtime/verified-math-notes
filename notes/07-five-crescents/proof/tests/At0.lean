import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool0 : List Nat := [0,1,6,7,14,15,23,31,39,40,47,48,53,54,55,56,57,58,59,60,61,62,63]
theorem poolOk0 : poolAt ⟨-1,-1,1⟩ = pool0 := by decide +kernel
theorem scanOk0 : scan pool0 5 0 0 = true := by decide +kernel
#print axioms scanOk0
end Crescents
