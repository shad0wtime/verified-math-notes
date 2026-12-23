import Great.JoinMixed
import Great.JoinShell
namespace Great

theorem growth {b : Nat} (hb : 4 ≤ b) (O : Universal (board b))
    (S₀ : Universal (shell 0 10)) (C : Neutral) : Universal (board (b+10)) := by
  obtain ⟨k,rfl⟩ : ∃ k, b=k+4 := ⟨b-4,by omega⟩
  have S := shell_everywhere S₀ (k+4)
  intro s t hs ht
  have sep (i : Nat) (h : board (k+4+10) i = true)
      (out : ¬board (k+4) i=true) : shell (k+4) 10 i=true := by
    apply (inShell ..).mpr
    have hu := (inBoard ..).mp h
    have hl : ¬ i<4*(k+4)+1 := by simpa using out
    omega
  by_cases so : board (k+4) s=true
  · by_cases to_ : board (k+4) t=true
    · exact old_old (k:=k+3) C so (O _ _ so to_)
    · exact old_shell O S so (sep t ht to_)
  · have sn := sep s hs so
    by_cases to_ : board (k+4) t=true
    · exact shell_old O S sn to_
    · exact shell_shell (k:=k+3) O sn (S _ _ sn (sep t ht to_))

theorem generalizeTen
    (B : ∀ n, 5 ≤ n → n ≤ 14 → Universal (board n))
    (S : Universal (shell 0 10)) (C : Neutral) :
    ∀ n, 5 ≤ n → Universal (board n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases H : n≤14
    · exact B n hn H
    · have prev : 5≤n-10 := by omega
      have lt : n-10<n := by omega
      have P := growth (b:=n-10) (by omega) (ih (n-10) lt prev) S C
      have eq : n-10+10=n := by omega
      rw [eq] at P; exact P
#print axioms generalizeTen
end Great
