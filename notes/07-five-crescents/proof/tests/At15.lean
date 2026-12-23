import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool15 : List Nat := [0,1,2,6,7,14,15,23,31,32,40,48,53,54,55,56,57,59,60,61,62,63]
theorem poolOk15 : poolAt ⟨-15,-23,29⟩ = pool15 := by decide +kernel
theorem scanOk15 : scan pool15 5 0 0 = true := by decide +kernel
#print axioms scanOk15
end Crescents
