import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool38 : List Nat := [0,1,2,7,15,23,24,32,40,41,48,49,54,55,56,57,58,59,60,61,62,63]
theorem poolOk38 : poolAt ⟨3,-5,5⟩ = pool38 := by decide +kernel
theorem scanOk38 : scan pool38 5 0 0 = true := by decide +kernel
#print axioms scanOk38
end Crescents
