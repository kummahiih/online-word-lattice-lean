import WordLattice.Online
import WordLattice.Min

/-! The squared first minimum after an append only needs a membership test.
All bounds below concern the positional specification, independently of the tree. -/
namespace WordLattice
variable {α : Type*} [DecidableEq α]

/-- If every diagonal entry exceeded two, there would be more positive-height
columns than letters. Propagate the required degree backwards from the last row. -/
theorem small_entry (w : List α) (hn : 0 < rank w) :
    ∃ i < rank w, diagEntry (rank w) (degree w) i ≤ 2 := by
  by_contra! h
  have bound (k : ℕ) (hk : k < rank w) :
      k + 2 ≤ degree w (rank w - 1 - k) := by
    induction k with
    | zero =>
      have ht := h (rank w - 1) (by omega)
      have he : rank w - 1 + 1 = rank w := by omega
      rw [diagEntry, ite_eq_left he, he, degree_end] at ht
      rw [Nat.sub_zero]
      omega
    | succ k ih =>
      have hi := ih (by omega)
      have ht := h (rank w - 1 - (k+1)) (by omega)
      rw [diagEntry, ite_eq_right (by omega),
        show rank w - 1 - (k+1) + 1 = rank w - 1 - k by omega] at ht
      omega
  have h₀ := bound (rank w - 1) (by omega)
  rw [Nat.sub_self] at h₀
  have := degree_le w 0
  omega

theorem least_append (w : List α) (a : α) :
    IsLeast {x | x ∈ entries (w ++ [a])} (if a ∈ w then (2 : ℤ) else 1) := by
  have hr := rank_append w a
  have lower (i : ℕ) (hi : i < rank (w ++ [a])) :
      (if a ∈ w then (2 : ℤ) else 1) ≤
        diagEntry (rank (w ++ [a])) (degree (w ++ [a])) i := by
    have hm := degree_anti (w ++ [a]) (show i ≤ i+1 by omega)
    unfold diagEntry
    by_cases h : i+1 = rank (w ++ [a])
    · have he := degree_end (w ++ [a])
      rw [ite_eq_left h, h]
      by_cases ha : a ∈ w
      · rw [ite_eq_left ha] at hr ⊢
        have := degree_positive w a (show i < rank w by omega)
        omega
      · rw [ite_eq_right ha]
        omega
    · rw [ite_eq_right h]
      split <;> omega
  constructor
  · apply List.mem_map.mpr
    by_cases ha : a ∈ w
    · have hp := index_lt ha
      rw [ite_eq_left ha] at hr
      obtain ⟨i, hi, he⟩ := small_entry (w ++ [a]) (by omega)
      have hb := lower i hi
      rw [ite_eq_left ha] at hb ⊢
      exact ⟨i, List.mem_range.mpr hi, le_antisymm he hb⟩
    · rw [ite_eq_right ha] at hr ⊢
      refine ⟨rank w, List.mem_range.mpr (by omega), ?_⟩
      have hz := degree_end (w ++ [a])
      rw [hr] at hz
      simp [diagEntry, hr, hz, degree_terminal_new ha]
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (show x ∈ entries (w ++ [a]) from hx)
    exact lower i (List.mem_range.mp hi)

theorem minimum_append_spec (w : List α) (a : α) :
    IsMinimum (wordGram (w ++ [a])) (if a ∈ w then 2 else 1) := by
  rw [wordGram_eq]
  exact gram_minimum _ _ (degree_anti _) (degree_end _) _ (least_append w a)

variable [Hashable α]

/-- Both implementations give the same attained lower bound. -/
theorem append_minimum (w : List α) (a : α) :
    ((State.run w).append a).tree.minimum = some ((State.run w).nextMinimum a) ∧
    (State.run w).nextMinimum a = (if a ∈ w then 2 else 1) ∧
    IsMinimum (wordGram (w ++ [a])) ((State.run w).nextMinimum a) := by
  have hs := State.valid_run w
  rw [(hs.append a).tree.minimum, State.nextMinimum]
  simp only [hs.mem]
  exact ⟨List.min?_eq_some_iff.mpr (least_append w a), trivial, minimum_append_spec w a⟩

end WordLattice
