import WordLattice.Word

/-! The integer incidence matrix and Gram are defined directly from positions.
Row degrees have a zero extension past the observed alphabet. -/
namespace WordLattice
open Matrix
variable {α : Type*} [DecidableEq α]

noncomputable def degree (w : List α) (i : ℕ) : ℕ :=
  (w.toFinset.filter fun a => i < height w a).card

theorem degree_le (w : List α) (i : ℕ) : degree w i ≤ rank w :=
  Finset.card_filter_le _ _

theorem degree_anti (w : List α) : Antitone (degree w) := by
  intro i j hij
  apply Finset.card_le_card
  intro a ha
  obtain ⟨hm, hh⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨hm, lt_of_le_of_lt hij hh⟩

theorem degree_end (w : List α) : degree w (rank w) = 0 := by
  simp [degree, Finset.filter_eq_empty_iff, height_le]

noncomputable def label (w : List α) (i : Fin (rank w)) : α := (order w).symm i

open scoped Classical in
noncomputable def incidence (w : List α) : Matrix (Fin (rank w)) (Fin (rank w)) ℤ :=
  Matrix.of fun i j => if Edge w (label w i) (label w j) then 1 else 0

noncomputable def wordGram (w : List α) : Matrix (Fin (rank w)) (Fin (rank w)) ℤ :=
  1 + incidence w * (incidence w)ᵀ

theorem incidence_prefix (w : List α) (i j : Fin (rank w)) :
    incidence w i j = if i.val < height w (label w j) then 1 else 0 := by
  have hm : label w i ∈ w := List.mem_toFinset.mp ((order w).symm i).property
  have he : index w (label w i) = i.val :=
    congrArg Fin.val ((order w).apply_symm_apply i)
  simp [incidence, edge_iff, hm, he]

theorem row_sum (w : List α) (i : Fin (rank w)) :
    ∑ j, incidence w i j = (degree w i : ℤ) := by
  simp_rw [incidence_prefix]
  let f (a : α) : ℤ := if i.val < height w a then 1 else 0
  calc
    _ = ∑ a : ↥w.toFinset, f a := Fintype.sum_equiv (order w).symm _ _ fun _ => rfl
    _ = ∑ a ∈ w.toFinset, f a := (Finset.sum_subtype _ (fun _ => Iff.rfl) f).symm
    _ = _ := Finset.sum_boole _ _

theorem wordGram_eq (w : List α) : wordGram w = gram (rank w) (degree w) := by
  ext i j
  simp only [wordGram, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
    Matrix.transpose_apply, gram, Matrix.of_apply]
  congr 1
  rcases le_total i.val j.val with h | h
  · rw [min_eq_right (degree_anti w h), ← row_sum w j]
    apply Finset.sum_congr rfl
    intro k _
    rw [incidence_prefix, incidence_prefix]
    split <;> split <;> simp
    omega
  · rw [min_eq_left (degree_anti w h), ← row_sum w i]
    apply Finset.sum_congr rfl
    intro k _
    rw [incidence_prefix, incidence_prefix]
    split <;> split <;> simp
    omega

/-- Only the column at the appended label can change. -/
theorem degree_append (w : List α) (c : α) (i : ℕ) (hi : i < rank w) :
    degree (w ++ [c]) i = degree w i + if c ∈ w ∧ i < height w c then 0 else 1 := by
  let S := w.toFinset.filter fun a => i < height w a
  have ins : ((w ++ [c]).toFinset.filter fun a => i < height (w ++ [c]) a) =
      insert c S := by
    ext a
    by_cases h : a = c
    · simp [h, height_append, hi]
    · simp [S, h, height_append]
  unfold degree
  rw [ins]
  change (insert c S).card = S.card + _
  have mem : c ∈ S ↔ c ∈ w ∧ i < height w c := by simp [S]
  by_cases h : c ∈ S
  · rw [Finset.insert_eq_of_mem h, ite_eq_left (mem.mp h), Nat.add_zero]
  · rw [Finset.card_insert_of_notMem h, ite_eq_right (mt mem.mpr h)]

theorem degree_terminal_new {w : List α} {c : α} (_hc : c ∉ w) :
    degree (w ++ [c]) (rank w) = 0 := by
  have bound (a : α) : height (w ++ [c]) a ≤ rank w := by
    rw [height_append]
    split
    · exact le_rfl
    · exact height_le _ _
  simp [degree, Finset.filter_eq_empty_iff, bound]

theorem degree_positive (w : List α) (c : α) {i : ℕ} (hi : i < rank w) :
    0 < degree (w ++ [c]) i := by
  apply Finset.card_pos.mpr
  exact ⟨c, by simp [height_append, hi]⟩

theorem unique_zero (w : List α) (i j : Fin (rank w))
    (hi : degree w i = 0) (hj : degree w j = 0) : i = j := by
  induction w using List.reverseRecOn with
  | nil => have := i.isLt; simp [rank] at this
  | append_singleton w c _ =>
    have h₁ := i.isLt
    have h₂ := j.isLt
    have hr := rank_append w c
    have h₃ : ¬ i.val < rank w := fun h => (degree_positive w c h).ne' hi
    have h₄ : ¬ j.val < rank w := fun h => (degree_positive w c h).ne' hj
    apply Fin.ext
    split at hr <;> omega

end WordLattice
