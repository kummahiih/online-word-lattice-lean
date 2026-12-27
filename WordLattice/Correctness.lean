import WordLattice.Determinant
import WordLattice.Review
import WordLattice.MinBlocks
import WordLattice.TreeRun

/-! The reference Gram uses an existential quantifier over pairs of positions.
The executable side folds the height dictionary and cached tree only. -/
namespace WordLattice
variable {α : Type*} [DecidableEq α]

/-- Root classification for words, discharging the zero-row condition. -/
theorem word_roots (w : List α) (x : Fin (rank w) → ℤ) :
    energy (wordGram w) x = 2 ↔ RootShape (degree w) x := by
  rw [wordGram_eq]
  exact gram_roots _ _ (degree_anti w) (degree_end w) (unique_zero w) x

variable [Hashable α]

theorem determinant_run (w : List α) : (State.run w).tree.det = (wordGram w).det := by
  rw [(State.valid_run w).tree.det, wordGram_eq, det_gram _ _ (degree_anti w) (degree_end w)]
  rfl

theorem empty_result : (State.run ([] : List α)).query = (1, none) := by
  simp [State.query, State.run, State.empty, Tree.empty, Tree.det, Tree.minimum, Tree.summary, pack]

theorem nonempty_result (w : List α) (h : w ≠ []) :
    ∃ b : ℤ, (State.run w).tree.minimum = some b ∧ IsMinimum (wordGram w) b := by
  induction w using List.reverseRecOn with
  | nil => exact False.elim (h rfl)
  | append_singleton w a _ =>
    rw [State.run_append]
    exact ⟨_, (append_minimum w a).1, (append_minimum w a).2.2⟩

/-- End-to-end verification for every prefix, including k beyond the word length.
The result includes a universal lower bound and an attaining integer vector. -/
theorem all_prefixes (w : List α) (k : ℕ) :
    let p := w.take k
    let q := (p.foldl State.append State.empty).query
    q.1 = (wordGram p).det ∧
    (p = [] → q = (1, none)) ∧
    (p ≠ [] → ∃ b : ℤ, q.2 = some b ∧
      (∀ x : Fin (rank p) → ℤ, x ≠ 0 → b ≤ energy (wordGram p) x) ∧
      ∃ x : Fin (rank p) → ℤ, x ≠ 0 ∧ energy (wordGram p) x = b) := by
  refine ⟨determinant_run (w.take k), ?_, nonempty_result (w.take k)⟩
  intro h
  change (State.run (w.take k)).query = _
  rw [h]
  exact empty_result

end WordLattice
