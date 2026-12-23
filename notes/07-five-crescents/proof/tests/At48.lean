import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool48 : List Nat := [0,1,2,3,7,8,9,15,16,23,24,32,40,41,48,49,55,56,57,61,62,63]
theorem poolOk48 : poolAt ⟨1,0,1⟩ = pool48 := by decide +kernel
theorem scanOk48 : scan pool48 5 0 0 = true := by decide +kernel
#print axioms scanOk48
end Crescents
