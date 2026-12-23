import Cut

namespace FrustratedParking
open Cut

theorem spot_clears_request {p : Nat} {v w : Street} {b : Bool}
    (h : spot p v = some (b,w)) : p ∉ w := by
  by_cases m : p ∈ v
  · simp [spot,m] at h
    obtain ⟨_,rfl⟩ := h
    simp
  · exact fun hm => m (spot_subset h p hm)

theorem spot_lucky_iff {p : Nat} {v w : Street} {b : Bool}
    (h : spot p v = some (b,w)) : b = true ↔ p ∈ v := by
  by_cases m : p ∈ v
  · simp [spot,m] at h
    simp [h.1,m]
  · cases v with
    | nil => simp [spot] at h
    | cons r rs =>
      by_cases q : p < r
      · simp [spot,m,q] at h
        simp [h.1,m]
      · simp [spot,m,q] at h

theorem drive_flags_length {ps v : Street} {bs : List Bool} {w : Street}
    (h : drive ps v = some (bs,w)) : bs.length = ps.length := by
  induction ps generalizing v bs w with
  | nil => simp [drive] at h; simp [← h.1]
  | cons p ps ih =>
    cases e : spot p v with
    | none => simp [drive,e] at h
    | some out =>
      obtain ⟨b,u⟩ := out
      cases d : drive ps u with
      | none => simp [drive,e,note,d] at h
      | some out =>
        obtain ⟨cs,t⟩ := out
        simp [drive,e,note,d] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [ih d]

/-- Two successive equal requests cannot have a lucky second driver on any
street. This is a property of the physical rule, not of a chosen block
shape or a count. -/
theorem consecutive_tie_not_lucky {p : Nat} {before after v : Street}
    {bs : List Bool} {w : Street}
    (success : drive (before ++ p :: p :: after) v = some (bs,w)) :
    bs[before.length+1]? = some false := by
  rw [drive_append] at success
  cases e : drive before v with
  | none => simp [e] at success
  | some q =>
    obtain ⟨pre,u⟩ := q
    have ll := drive_flags_length e
    cases f : spot p u with
    | none => simp [e,drive,f] at success
    | some out =>
      obtain ⟨b₁,u₁⟩ := out
      have no := spot_clears_request f
      cases g : spot p u₁ with
      | none => simp [e,drive,f,g,note] at success
      | some out =>
        obtain ⟨b₂,u₂⟩ := out
        have n : b₂ = false := by
          have h := spot_lucky_iff g
          cases b₂ <;> simp_all
        subst b₂
        cases h : drive after u₂ with
        | none => simp [e,drive,f,g,note,h] at success
        | some out =>
          obtain ⟨last,r⟩ := out
          simp [e,drive,f,g,note,h] at success
          obtain ⟨rfl,rfl⟩ := success
          rw [← ll]
          simp

end FrustratedParking

#print axioms FrustratedParking.consecutive_tie_not_lucky
