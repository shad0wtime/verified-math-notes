import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool49 : List Nat := [0,1,2,3,4,7,8,9,15,16,23,24,32,40,48,49,55,56,57,61,62,63]
theorem poolOk49 : poolAt ⟨5,1,5⟩ = pool49 := by decide +kernel
theorem scanOk49 : scan pool49 5 0 0 = true := by decide +kernel
#print axioms scanOk49
end Crescents
