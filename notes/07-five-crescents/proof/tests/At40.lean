import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool40 : List Nat := [0,1,2,7,8,15,23,24,32,40,41,48,49,54,55,56,57,59,60,61,62,63]
theorem poolOk40 : poolAt ⟨19,-25,29⟩ = pool40 := by decide +kernel
theorem scanOk40 : scan pool40 5 0 0 = true := by decide +kernel
#print axioms scanOk40
end Crescents
