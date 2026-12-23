import Sowing
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
open Sowing

namespace K1
abbrev a0 := uniform 1
theorem c0 : Covers 1 0 a0 := covers0 _
def a1 : Graph := #[⟨false,[(0,1),(1,0)]⟩,⟨true,[(0,2)]⟩,⟨false,[(2,1)]⟩]
def t1 : MapTable := #[#[2,3,4]]
theorem c1 : Covers 1 1 a1 := next_covers c0 ⟨t1,by rfl,by decide,by rfl⟩
def a2 : Graph := #[⟨false,[(0,1),(0,2),(1,0)]⟩,⟨false,[(0,3)]⟩,⟨false,[(0,4)]⟩,⟨false,[(0,5),(2,1)]⟩,⟨false,[(1,6),(2,2)]⟩,⟨false,[(1,7)]⟩,⟨true,[]⟩,⟨false,[(0,8)]⟩,⟨false,[(1,9)]⟩,⟨false,[(3,6)]⟩]
def t2 : MapTable := #[#[2,4,6],#[3,8,7,10],#[5,9,11]]
theorem c2 : Covers 1 2 a2 := next_covers c1 ⟨t2,by rfl,by decide,by rfl⟩
def a3 : Graph := #[⟨false,[(0,1),(0,2),(1,0)]⟩,⟨false,[(0,3)]⟩,⟨false,[(0,4)]⟩,⟨false,[(0,5),(2,1)]⟩,⟨false,[(0,6),(0,7),(2,2)]⟩,⟨false,[(1,8)]⟩,⟨true,[]⟩,⟨false,[(1,9)]⟩,⟨false,[(0,10)]⟩,⟨false,[(0,11)]⟩,⟨false,[(1,12)]⟩,⟨false,[(1,13)]⟩,⟨false,[(1,14)]⟩,⟨false,[(2,6)]⟩,⟨false,[(0,15)]⟩,⟨false,[(1,16)]⟩,⟨false,[(0,17)]⟩,⟨false,[(4,6)]⟩]
def t3 : MapTable := #[#[2,1,1],#[3,1,7,12],#[4,1,9,13],#[5,10,14],#[6,11,15],#[1,16],#[1,8,1,1,1],#[1,1,17],#[1,18],#[1,1,19]]
theorem c3 : Covers 1 3 a3 := next_covers c2 ⟨t3,by rfl,by decide,by rfl⟩
def a4 : Graph := #[⟨false,[(0,1),(1,0)]⟩,⟨false,[(0,2)]⟩,⟨false,[(0,3),(2,1)]⟩,⟨false,[(1,4)]⟩,⟨false,[(0,5)]⟩,⟨false,[(1,6)]⟩,⟨false,[(1,7),(1,8)]⟩,⟨true,[]⟩,⟨false,[(0,9)]⟩,⟨false,[(1,10)]⟩,⟨false,[(0,11)]⟩,⟨false,[(3,7)]⟩]
def t4 : MapTable := #[#[2,1,1],#[1,1,1,1],#[3,1,5,7],#[1,1,1],#[4,6,8],#[1,1],#[1,9,1,1,1,1],#[1,10],#[1,1,1],#[1,1,11],#[1,1],#[1,12],#[1,1,1],#[1,1,13],#[1,1,1],#[1,1],#[1,1,1],#[1,1]]
theorem c4 : Covers 1 4 a4 := next_covers c3 ⟨t4,by rfl,by decide,by rfl⟩
def a5 : Graph := #[⟨false,[(0,1),(1,0)]⟩,⟨false,[(0,2)]⟩,⟨false,[(0,3),(0,4),(2,1)]⟩,⟨false,[(1,5)]⟩,⟨false,[(1,6)]⟩,⟨false,[(0,7)]⟩,⟨false,[(0,8)]⟩,⟨false,[(1,9)]⟩,⟨false,[(1,10)]⟩,⟨false,[(0,11)]⟩,⟨false,[(1,12)]⟩,⟨true,[]⟩,⟨false,[(0,13)]⟩,⟨false,[(1,14)]⟩,⟨false,[(0,15)]⟩,⟨false,[(2,11)]⟩]
def t5 : MapTable := #[#[2,1,1],#[3,1,6,10],#[4,8,12],#[5,14],#[7,1,15],#[9,16],#[11,1,17],#[1,13,1,1,1],#[1,1,1],#[1,1],#[1,1,1],#[1,1]]
theorem c5 : Covers 1 5 a5 := next_covers c4 ⟨t5,by rfl,by decide,by rfl⟩
def a6 : Graph := #[⟨false,[(0,1),(1,0)]⟩,⟨false,[(0,2)]⟩,⟨false,[(0,3),(2,1)]⟩,⟨false,[(1,4)]⟩,⟨false,[(0,5)]⟩,⟨false,[(1,6)]⟩,⟨false,[(1,7)]⟩,⟨false,[(0,8)]⟩,⟨false,[(1,9)]⟩,⟨false,[(0,10)]⟩,⟨false,[(1,11)]⟩,⟨true,[]⟩]
def t6 : MapTable := #[#[2,1,1],#[3,1,5,7],#[4,6,8],#[1,9],#[1,1],#[1,1,10],#[1,1,1],#[1,11],#[1,1],#[1,1,12],#[1,1,1],#[1,13,1,1],#[1,1,1],#[1,1],#[1,1,1],#[1,1]]
theorem c6 : Covers 1 6 a6 := next_covers c5 ⟨t6,by rfl,by decide,by rfl⟩
def a7 : Graph := #[⟨false,[(0,1),(1,0)]⟩,⟨false,[(0,2)]⟩,⟨false,[(0,3),(2,1)]⟩,⟨false,[(1,4)]⟩,⟨false,[(0,5)]⟩,⟨false,[(1,6)]⟩,⟨false,[(1,7)]⟩,⟨false,[(0,8)]⟩,⟨false,[(1,9)]⟩,⟨false,[(0,10)]⟩,⟨false,[(0,11)]⟩,⟨true,[]⟩]
def t7 : MapTable := #[#[2,1,1],#[3,1,1,1],#[4,1,1],#[5,1],#[6,1,1],#[7,1],#[8,1,1],#[9,1,1],#[10,1],#[11,1,1],#[12,1],#[1,13,1]]
theorem c7 : Covers 1 7 a7 := next_covers c6 ⟨t7,by rfl,by decide,by rfl⟩
def d : Array Nat := #[11,10,9,8,7,6,5,4,3,2,1,0]
theorem shortest {n b} (hp : Play 1 n 7 b) : 11 ≤ n := least_bound c7 (d:=d) (by rfl) hp
#print axioms shortest
def a8 : Graph := empty
def t8 : MapTable := #[#[1,1,1],#[1,1,1,1],#[1,1,1],#[1,1],#[1,1,1],#[1,1],#[1,1,1],#[1,1,1],#[1,1],#[1,1,1],#[1,1],#[1]]
theorem c8 : Covers 1 8 a8 := next_covers c7 ⟨t8,by rfl,by decide,by rfl⟩
theorem bound {n r b} (hp : Play 1 n r b) : r ≤ 7 := ceiling c8 hp
#print axioms bound
end K1
