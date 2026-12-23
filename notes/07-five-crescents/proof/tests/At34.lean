import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool34 : List Nat := [0,1,2,3,4,6,7,8,9,15,23,31,32,40,48,49,55,56,57,61,62,63]
theorem poolOk34 : poolAt ⟨11,13,29⟩ = pool34 := by decide +kernel
theorem scanOk34 : scan pool34 5 0 0 = true := by decide +kernel
#print axioms scanOk34
end Crescents
