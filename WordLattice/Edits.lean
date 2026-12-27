import WordLattice.Reference

/-! The diagonal is a specification. The right sides of the edit laws use
only the old list, the dictionary result and the old rank. -/
namespace WordLattice
variable {α : Type*} [DecidableEq α]

noncomputable def entries (w : List α) := diagonal (rank w) (degree w)

@[simp] theorem length_entries (w : List α) : (entries w).length = rank w := by
  simp [entries, diagonal]

theorem get_entries (w : List α) (i : ℕ) (hi : i < (entries w).length) :
    (entries w)[i] = diagEntry (rank w) (degree w) i := by
  simp [entries, diagonal]

/-- A one-based change, with height zero contributing nothing. -/
def bump (l : List ℤ) (r : ℕ) (z : ℤ) : List ℤ :=
  if r = 0 then l else l.modify (r-1) (· + z)

@[simp] theorem length_bump (l : List ℤ) (r : ℕ) (z : ℤ) :
    (bump l r z).length = l.length := by unfold bump; split <;> simp

theorem get_bump (l : List ℤ) (r : ℕ) (z : ℤ) (i : ℕ) (hi : i < (bump l r z).length) :
    (bump l r z)[i] = l[i]'(by simpa using hi) + if i+1 = r then z else 0 := by
  by_cases hr : r = 0
  · simp [bump, hr]
  · have eq : r - 1 = i ↔ i+1 = r := by omega
    simp [bump, hr, List.getElem_modify, eq]
    split <;> simp

theorem entries_new {w : List α} {a : α} (ha : a ∉ w) :
    entries (w ++ [a]) = bump (entries w) (rank w) 2 ++ [1] := by
  have hr : rank (w ++ [a]) = rank w + 1 := by simp [rank_append, ha]
  have hd (i : ℕ) (hi : i < rank w) : degree (w ++ [a]) i = degree w i + 1 := by
    simp [degree_append w a i hi, ha]
  apply List.ext_getElem (by simp [hr])
  intro i hi _
  rw [get_entries, diagEntry, hr]
  rw [length_entries, hr] at hi
  by_cases hm : i < rank w
  · rw [List.getElem_append_left (by simpa), get_bump, get_entries, diagEntry, hd i hm]
    by_cases h : i+1 = rank w
    · rw [h, degree_terminal_new ha, degree_end w]
      simp
      omega
    · rw [hd (i+1) (by omega)]
      split_ifs <;> omega
  · have hz := degree_end (w ++ [a])
    rw [hr] at hz
    rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt hm)]
    simp [show i = rank w by omega, degree_terminal_new ha, hz]

private theorem degree_repeat {w : List α} {a : α} (ha : a ∈ w)
    (i : ℕ) (hi : i ≤ rank w) :
    degree (w ++ [a]) i =
      degree w i + if height w a ≤ i ∧ i < rank w then 1 else 0 := by
  rcases hi.eq_or_lt with h | h
  · have hz := degree_end (w ++ [a])
    rw [rank_append, ite_eq_left ha] at hz
    simp [h, hz, degree_end]
  · rw [degree_append w a i h]
    split_ifs <;> simp_all
    omega

theorem entries_repeat {w : List α} {a : α} (ha : a ∈ w) :
    entries (w ++ [a]) =
      if height w a < rank w then
        (bump (entries w) (height w a) (-1)).modify (rank w - 1) (· + 1)
      else entries w := by
  have hr : rank (w ++ [a]) = rank w := by simp [rank_append, ha]
  split
  · apply List.ext_getElem (by simp [hr])
    intro i hi _
    rw [get_entries, diagEntry, hr, List.getElem_modify]
    simp only [get_bump, get_entries, diagEntry]
    rw [length_entries, hr] at hi
    rw [degree_repeat ha i hi.le, degree_repeat ha (i+1) hi]
    split_ifs <;> omega
  · apply List.ext_getElem (by simp [hr])
    intro i hi _
    rw [get_entries, get_entries, diagEntry, diagEntry, hr]
    rw [length_entries, hr] at hi
    rw [degree_repeat ha i hi.le, degree_repeat ha (i+1) hi]
    split_ifs <;> omega

end WordLattice
