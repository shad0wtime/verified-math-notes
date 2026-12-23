import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool45 : List Nat := [0,1,2,7,8,15,16,24,32,40,41,48,49,54,55,56,57,58,59,60,61,62,63]
theorem poolOk45 : poolAt ⟨1,-1,1⟩ = pool45 := by decide +kernel
theorem scanOk45 : scan pool45 5 0 0 = true := by decide +kernel
#print axioms scanOk45
end Crescents
