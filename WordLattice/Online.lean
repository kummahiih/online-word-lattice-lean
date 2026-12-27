import WordLattice.Stream
import WordLattice.Edits

/-! Local edits preserve the specification after a single append. -/
namespace WordLattice.State

variable {α : Type*} [DecidableEq α] [Hashable α]

structure Valid (s : State α) (w : List α) : Prop where
  size : s.last.size = rank w
  lookup (a : α) : s.last[a]? = if a ∈ w then some (height w a) else none
  tree : s.tree.Valid (entries w)

theorem valid_empty : (empty : State α).Valid [] :=
  ⟨by simp [empty, rank], fun a => by simp [empty], Tree.valid_empty⟩

variable {s : State α} {w : List α}

theorem Valid.mem (hs : s.Valid w) (a : α) : a ∈ s.last ↔ a ∈ w := by
  rw [Std.HashMap.mem_iff_isSome_getElem?, hs.lookup]
  split <;> simp_all

private theorem valid_bump {t : Tree} {l : List ℤ} (ht : t.Valid l)
    (r : ℕ) (z : ℤ) (hr : r ≤ l.length) :
    (if r = 0 then t else t.add (r-1) z).Valid (bump l r z) := by
  unfold bump
  split
  · exact ht
  · exact ht.add _ _ (by omega)

theorem Valid.append (hs : s.Valid w) (a : α) : (s.append a).Valid (w ++ [a]) := by
  constructor
  · simp [State.append, Std.HashMap.size_insert, hs.mem, hs.size, rank_append]
  · intro b
    simp only [State.append, Std.HashMap.getElem?_insert, beq_iff_eq, hs.size,
      hs.lookup, List.mem_append, List.mem_singleton, height_append]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab, Ne.symm hab]
  · simp only [State.append, hs.size, hs.lookup]
    by_cases ha : a ∈ w
    · rw [ite_eq_left ha, entries_repeat ha, update]
      split
      · have hb := valid_bump hs.tree (height w a) (-1) (by simp [height_le])
        exact hb.add _ _ (by simp; omega)
      · exact hs.tree
    · rw [ite_eq_right ha, entries_new ha, update]
      have hb := valid_bump hs.tree (rank w) 2 (by simp)
      simpa only [length_bump, length_entries] using hb.push 1

/-- All state fields agree with the positional reference after any finite run. -/
theorem valid_run (w : List α) : (run w).Valid w := by
  induction w using List.reverseRecOn with
  | nil => exact valid_empty
  | append_singleton w a ih => rw [run_append]; exact ih.append a

end WordLattice.State
