import AllResults
open CarryInheritance.Recognition

/-! Executable regressions, supplementary to the universal theorem. No
evaluation primitive is used as an oracle inside any of the proofs. -/
def exercise (k G m b : Nat) (hk : 2≤k) (hG : k<G) (hm : 2≤m) (hb : m<b) :
    Bool × Bool :=
  (@decide _ (someInheritsDecider hk hG hm hb),@decide _ (everyInheritsDecider hk hG hm hb))
#eval do
  let cases := [("2,3; 2,3",exercise 2 3 2 3 (by decide) (by decide) (by decide) (by decide),(false,false)),
    ("2,4; 2,3",exercise 2 4 2 3 (by decide) (by decide) (by decide) (by decide),(false,true)),
    ("3,14; 2,3",exercise 3 14 2 3 (by decide) (by decide) (by decide) (by decide),(true,true))]
  for (name,actual,expected) in cases do
    if actual != expected then throw (IO.userError ("regression: " ++ name ++ ": " ++ reprStr actual))
    IO.println (name ++ " -> (some, every) = " ++ reprStr actual)
