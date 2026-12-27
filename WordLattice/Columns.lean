import WordLattice.Reference

/-! Strict first and last positions, and the number of columns of a given height. -/
namespace WordLattice
variable {α : Type*} {w : List α} {b : α} {j : ℕ}

/-- The final occurrence of `b` in the word, indexed from zero. -/
def LastAt (w : List α) (b : α) (j : ℕ) : Prop :=
  w[j]? = some b ∧ ∀ k, w[k]? = some b → k ≤ j

theorem exists_lastAt (hb : b ∈ w) : ∃ j, LastAt w b j := by
  classical
  let s := (Finset.range w.length).filter fun k => w[k]? = some b
  have mem (k : ℕ) (h : w[k]? = some b) : k ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp h).choose, h⟩
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hb
  have hs : s.Nonempty := ⟨k, mem k hk⟩
  exact ⟨s.max' hs, (Finset.mem_filter.mp (s.max'_mem hs)).2,
    fun i hi => s.le_max' i (mem i hi)⟩

theorem edge_iff_mem_take (h : LastAt w b j) (a : α) :
    Edge w a b ↔ a ∈ w.take j := by
  constructor
  · rintro ⟨i, k, hik, hi, hk⟩
    exact List.mem_iff_getElem?.mpr
      ⟨i, (List.getElem?_take_of_lt (lt_of_lt_of_le hik (h.2 k hk))).trans hi⟩
  · intro hm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    have hij := (List.getElem?_eq_some_iff.mp hi).choose
    rw [List.length_take] at hij
    exact ⟨i, j, by omega, (List.getElem?_take_of_lt (by omega)).symm.trans hi, h.1⟩

variable [DecidableEq α]

/-- An absent row has index `w.length` in the positional test. Taking `a = b`
shows exactly why a single occurrence cannot give a loop. -/
theorem edge_iff_first_lt_last (h : LastAt w b j) (a : α) :
    Edge w a b ↔ w.idxOf a < j := by
  rw [edge_iff_mem_take h]
  by_cases ha : a ∈ w
  · exact List.mem_take_iff_idxOf_lt ha
  · have hj := (List.getElem?_eq_some_iff.mp h.1).choose
    rw [List.idxOf_eq_length_iff.mpr ha]
    exact iff_of_false (fun hm => ha (List.mem_of_mem_take hm)) (by omega)

theorem height_eq_rank_take (h : LastAt w b j) : height w b = rank (w.take j) := by
  unfold height rank
  congr 1
  ext a
  simp only [Finset.mem_filter, List.mem_toFinset, edge_iff_mem_take h]
  exact ⟨And.right, fun ha => ⟨List.mem_of_mem_take ha, ha⟩⟩

/-- At zero-based index `i` the drop counts height `i+1`. Height zero is excluded. -/
theorem degree_gap (w : List α) (i : ℕ) :
    degree w i - degree w (i + 1) =
      (w.toFinset.filter fun b => height w b = i + 1).card := by
  let s := w.toFinset.filter fun b => i < height w b
  have part := Finset.card_filter_add_card_filter_not (s := s) (fun b => i + 1 < height w b)
  have next : (s.filter fun b => i + 1 < height w b) =
      (w.toFinset.filter fun b => i + 1 < height w b) := by
    ext b
    simp only [s, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
  have exactHeight : (s.filter fun b => ¬ i + 1 < height w b) =
      (w.toFinset.filter fun b => height w b = i + 1) := by
    ext b
    simp only [s, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, by omega⟩, fun h => ⟨⟨h.1, by omega⟩, by omega⟩⟩
  rw [next, exactHeight] at part
  unfold degree
  unfold s at part
  omega

end WordLattice
