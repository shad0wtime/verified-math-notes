import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool39 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,15,23,31,32,40,48,49,56,57,62,63]
theorem poolOk39 : poolAt ⟨3,5,5⟩ = pool39 := by decide +kernel
theorem scanOk39 : scan pool39 5 0 0 = true := by decide +kernel
#print axioms scanOk39
end Crescents
