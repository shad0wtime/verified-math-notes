import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool27 : List Nat := [0,1,2,3,4,6,7,8,9,14,15,23,31,32,40,48,55,56,57,61,62,63]
theorem poolOk27 : poolAt ⟨1,17,29⟩ = pool27 := by decide +kernel
theorem scanOk27 : scan pool27 5 0 0 = true := by decide +kernel
#print axioms scanOk27
end Crescents
