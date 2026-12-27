import WordLattice.Named
import WordLattice.Online

/-! A pair of dictionary scans, with no dense matrix and no tree. -/
namespace WordLattice
variable {α : Type*} [DecidableEq α]

theorem loop_iff (w : List α) (a : α) : Edge w a a ↔ 2 ≤ w.count a := by
  rw [edge_sublist, ← List.replicate_sublist_iff]
  rfl

theorem edge_reverse (w : List α) (a b : α) : Edge w.reverse a b ↔ Edge w b a := by
  rw [edge_sublist, List.sublist_reverse_iff, edge_sublist]
  rfl

theorem namedIn_reverse (w : List α) : namedIn w = namedOut w.reverse := by
  funext a b
  have he (x y : α) : namedEntry w.reverse x y = namedEntry w y x := by
    unfold namedEntry
    split_ifs with h k k
    · rfl
    · exact (k ((edge_reverse ..).mp h)).elim
    · exact (h ((edge_reverse ..).mpr k)).elim
    · rfl
  simp only [namedIn, namedOut, he, List.toFinset_reverse]

theorem height_reverse (w : List α) (a : α) : height w.reverse a = (rowSet w a).card := by
  unfold height rowSet
  congr 1
  ext x
  simp only [Finset.mem_filter, List.toFinset_reverse, edge_reverse]

variable [Hashable α]

def scan (w : List α) : Std.HashMap α ℕ :=
  w.foldl (fun (t : Std.HashMap α ℕ) a => t.insert a t.size) ∅

theorem scan_eq (w : List α) : scan w = (State.run w).last := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [State.run_append]
    simp only [State.append, scan, List.foldl_append, List.foldl_cons, List.foldl_nil] at *
    rw [ih]

/-- An absent label has no entry, even when both numerical degrees would be zero. -/
def signature (w : List α) : α → Option (ℕ × ℕ) :=
  let outgoing := scan w.reverse
  let incoming := scan w
  fun a => do return (← outgoing[a]?, ← incoming[a]?)

theorem signature_eq (w : List α) (a : α) :
    signature w a = if a ∈ w then some ((rowSet w a).card, height w a) else none := by
  simp only [signature, scan_eq, (State.valid_run _).lookup, List.mem_reverse, height_reverse]
  split <;> rfl

theorem simon_iff_scans (u v : List α) : SimonTwo u v ↔ signature u = signature v := by
  rw [simon_iff_dictionary]
  constructor
  · intro h
    funext a
    have hm : a ∈ u ↔ a ∈ v := by rw [← List.mem_toFinset, h.1, List.mem_toFinset]
    rw [signature_eq, signature_eq]
    by_cases ha : a ∈ u
    · obtain ⟨ho, hi⟩ := h.2 a (List.mem_toFinset.mpr ha)
      rw [ite_eq_left ha, ite_eq_left (hm.mp ha), ho, hi]
    · rw [ite_eq_right ha, ite_eq_right (mt hm.mpr ha)]
  · intro h
    have eq (a : α) := congrFun h a
    simp only [signature_eq] at eq
    constructor
    · ext a
      have e := eq a
      simp only [List.mem_toFinset]
      split_ifs at e <;> simp_all
    · intro a ha
      have e := eq a
      rw [ite_eq_left (List.mem_toFinset.mp ha)] at e
      split at e
      · simpa using e
      · simp at e

end WordLattice
