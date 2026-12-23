import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool44 : List Nat := [0,1,2,3,7,8,9,15,23,24,32,40,41,48,49,55,56,57,60,61,62,63]
theorem poolOk44 : poolAt ⟨27,-5,29⟩ = pool44 := by decide +kernel
theorem scanOk44 : scan pool44 5 0 0 = true := by decide +kernel
#print axioms scanOk44
end Crescents
