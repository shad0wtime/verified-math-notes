import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool50 : List Nat := [0,1,2,3,4,7,8,9,10,15,16,23,24,32,40,48,49,56,57,61,62,63]
theorem poolOk50 : poolAt ⟨5,3,5⟩ = pool50 := by decide +kernel
theorem scanOk50 : scan pool50 5 0 0 = true := by decide +kernel
#print axioms scanOk50
end Crescents
