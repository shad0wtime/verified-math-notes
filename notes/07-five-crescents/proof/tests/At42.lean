import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool42 : List Nat := [0,1,2,3,7,8,15,23,24,32,40,41,48,49,54,55,56,57,60,61,62,63]
theorem poolOk42 : poolAt ⟨23,-15,29⟩ = pool42 := by decide +kernel
theorem scanOk42 : scan pool42 5 0 0 = true := by decide +kernel
#print axioms scanOk42
end Crescents
