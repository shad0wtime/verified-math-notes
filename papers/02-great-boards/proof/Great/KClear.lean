import Great.KernelCore
namespace Great
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def joinState (s t : State) : State := fun i => s i || t i
theorem neutralK {j : Nat} (hj : j < 4) : Play (shell 0 11) (joinState (shell 1 10) (peg (v 0 j))) (peg (v 0 j)) := by
  have H : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases H with h|h|h|h <;> subst j
  · have h : run (shell 0 11) (unpack 40 14191304332570708614083534683406679350914167309341356107156419582607166712586612921625227312621626367176715) (fullMask 5 45 ||| 2^(v 0 0)) = some (2^(v 0 0)) := by rfl
    have P := run_sound h
    have E (a b : Nat) : bitState (a ||| b) = joinState (bitState a) (bitState b) := by funext i; simp [bitState,joinState]
    rw [E,bitState_full (lo:=5) (hi:=45) (by decide), bitState_peg] at P
    exact P
  · have h : run (shell 0 11) (unpack 40 50959094278149311007656616314730602875626847330536722376960216296370034376740530000638943365981315688316947) (fullMask 5 45 ||| 2^(v 0 1)) = some (2^(v 0 1)) := by rfl
    have P := run_sound h
    have E (a b : Nat) : bitState (a ||| b) = joinState (bitState a) (bitState b) := by funext i; simp [bitState,joinState]
    rw [E,bitState_full (lo:=5) (hi:=45) (by decide), bitState_peg] at P
    exact P
  · have h : run (shell 0 11) (unpack 40 87439635864782252419709441509992160372256814821511814426161867898255255986207672918272238513058380811358235) (fullMask 5 45 ||| 2^(v 0 2)) = some (2^(v 0 2)) := by rfl
    have P := run_sound h
    have E (a b : Nat) : bitState (a ||| b) = joinState (bitState a) (bitState b) := by funext i; simp [bitState,joinState]
    rw [E,bitState_full (lo:=5) (hi:=45) (by decide), bitState_peg] at P
    exact P
  · have h : run (shell 0 11) (unpack 40 124207425810360854813282523260118766571035748938576785134958470804936704760602238650146540904300684809363459) (fullMask 5 45 ||| 2^(v 0 3)) = some (2^(v 0 3)) := by rfl
    have P := run_sound h
    have E (a b : Nat) : bitState (a ||| b) = joinState (bitState a) (bitState b) := by funext i; simp [bitState,joinState]
    rw [E,bitState_full (lo:=5) (hi:=45) (by decide), bitState_peg] at P
    exact P
#print axioms neutralK
end Great
