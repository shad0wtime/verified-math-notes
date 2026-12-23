import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool51 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,15,16,23,24,32,40,48,49,56,57,62,63]
theorem poolOk51 : poolAt ⟨1,1,1⟩ = pool51 := by decide +kernel
theorem scanOk51 : scan pool51 5 0 0 = true := by decide +kernel
#print axioms scanOk51
end Crescents
