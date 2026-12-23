import FourSeedData
open Sowing Sowing.Packed Sowing.Packed.Fourth

/-- Export *the actual Lean datum*, not the Python proposal. Edge order is not
semantically significant and is reversed by the compact storage format. -/
def main : IO Unit := do
  let stdout ← IO.getStdout
  for q in [0:28116] do
    let n := Sowing.Packed.node A26 q
    let es := n.edges.reverse.map (fun e => toString e.1 ++ ":" ++ toString e.2)
    stdout.putStrLn (toString q ++ "|" ++ (if n.final then "1" else "0") ++ "|" ++ String.intercalate "," es)
