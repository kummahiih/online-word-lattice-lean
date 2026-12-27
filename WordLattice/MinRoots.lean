import WordLattice.Min
import Mathlib.Tactic.Linarith

/-! The complete root classification. -/
namespace WordLattice
variable {n : ℕ}

/-- The two families of candidates, including both signs. -/
def RootShape (d : ℕ → ℕ) (x : Fin n → ℤ) : Prop :=
  (∃ i : Fin n, d i = 1 ∧ (x = axis i ∨ x = -axis i)) ∨
  (∃ i j : Fin n, i < j ∧ d i = d j ∧
    (x = axis i - axis j ∨ x = -(axis i - axis j)))

private theorem small_coordinate {x : Fin n → ℤ} (hs : ∑ k, x k ^ 2 ≤ 2)
    (i : Fin n) (hi : x i ≠ 0) : x i = 1 ∨ x i = -1 := by
  have he := (Finset.single_le_sum (f := fun k => x k ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)).trans hs
  by_contra hn
  have h : x i ≥ 2 ∨ x i ≤ -2 := by omega
  rcases h with h | h <;> nlinarith

private theorem two_coordinates {x : Fin n → ℤ} (hs : ∑ k, x k ^ 2 ≤ 2)
    {i j : Fin n} (hij : i ≠ j) (hi : x i ≠ 0) (hj : x j ≠ 0) :
    x = Pi.single i (x i) + Pi.single j (x j) := by
  funext k
  by_cases hki : k = i
  · simp [hki, Pi.single_eq_of_ne hij]
  by_cases hkj : k = j
  · simp [hkj, Pi.single_eq_of_ne hij.symm]
  simp only [Pi.add_apply, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, add_zero]
  by_contra hk
  have hb : ∑ l ∈ ({k, i, j} : Finset (Fin n)), x l ^ 2 ≤ 2 := by
    refine le_trans ?_ hs
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  rw [Finset.sum_insert (by simp [hki, hkj]), Finset.sum_pair hij] at hb
  have hi' := sq_pos_of_ne_zero hi
  have hj' := sq_pos_of_ne_zero hj
  have hk' := sq_pos_of_ne_zero hk
  omega

private theorem no_same_sign {d : ℕ → ℕ}
    (hu : ∀ i j : Fin n, d i = 0 → d j = 0 → i = j)
    {i j : Fin n} (hij : i ≠ j) :
    energy (gram n d) (axis i + axis j) ≠ 2 := by
  rw [gram_sum d hij]
  intro h
  exact hij (hu i j (by omega) (by omega))

/-- Theorem 2. At most one zero degree rules out nontrivial same-sign sums. -/
theorem gram_roots (n : ℕ) (d : ℕ → ℕ) (hd : Antitone d) (hz : d n = 0)
    (hu : ∀ i j : Fin n, d i = 0 → d j = 0 → i = j) (x : Fin n → ℤ) :
    energy (gram n d) x = 2 ↔ RootShape d x := by
  constructor
  · intro hx
    have hn : x ≠ 0 := by
      intro hx0
      simp [hx0, energy] at hx
    obtain ⟨i, hi, hfirst⟩ := first_nonzero hn
    have hs := gram_euclidean_bound d hd hz x
    rw [hx] at hs
    by_cases h : ∃ j, j ≠ i ∧ x j ≠ 0
    · obtain ⟨j, hji, hj⟩ := h
      have hij : i < j := lt_of_le_of_ne (hfirst j hj) hji.symm
      have he := two_coordinates hs hij.ne hi hj
      have hsigned : x = axis i - axis j ∨ x = -(axis i - axis j) := by
        rcases small_coordinate hs i hi with a | a <;>
          rcases small_coordinate hs j hj with b | b <;> rw [a, b] at he
        · rw [show x = axis i + axis j from he] at hx
          exact (no_same_sign hu hij.ne hx).elim
        · left
          simpa only [axis, Pi.single_neg, sub_eq_add_neg] using he
        · right
          simpa only [axis, Pi.single_neg, sub_eq_add_neg, neg_add, neg_neg] using he
        · have e : x = -(axis i + axis j) := by
            simpa only [axis, Pi.single_neg, neg_add] using he
          rw [e, energy_neg] at hx
          exact (no_same_sign hu hij.ne hx).elim
      refine Or.inr ⟨i, j, hij, ?_, hsigned⟩
      rcases hsigned with he' | he'
      · rw [he', gram_diff d hd hij] at hx
        omega
      · rw [he', energy_neg, gram_diff d hd hij] at hx
        omega
    · have he := just_one h
      have hsigned : x = axis i ∨ x = -axis i := by
        rcases small_coordinate hs i hi with a | a <;> rw [a] at he
        · exact Or.inl he
        · exact Or.inr (he.trans (Pi.single_neg i 1))
      refine Or.inl ⟨i, ?_, hsigned⟩
      rcases hsigned with he' | he'
      · rw [he', gram_axis] at hx
        omega
      · rw [he', energy_neg, gram_axis] at hx
        omega
  · rintro (⟨i, hi, rfl | rfl⟩ | ⟨i, j, hij, hdij, rfl | rfl⟩)
    · rw [gram_axis, hi]; rfl
    · rw [energy_neg, gram_axis, hi]; rfl
    · rw [gram_diff d hd hij, hdij]; omega
    · rw [energy_neg, gram_diff d hd hij, hdij]; omega

end WordLattice
