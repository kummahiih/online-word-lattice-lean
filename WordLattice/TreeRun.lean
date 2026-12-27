import WordLattice.Stream
import WordLattice.TreeCost

/-! A deterministic charge for each branch of the executable state update.
We count only tree operations. Dictionary costs are separate. -/
namespace WordLattice.State

variable {α : Type*} [DecidableEq α] [Hashable α]

/-- Number of elementary edits and number of tree nodes constructed by `update`. -/
def charge (t : Tree) (m : ℕ) : Option ℕ → ℕ × ℕ
  | none =>
    if m = 0 then (1, t.pushCost m)
    else (2, t.path (m-1) + (t.add (m-1) 2).pushCost m)
  | some r =>
    if r < m then
      if r = 0 then (1, t.path (m-1))
      else (2, t.path (r-1) + (t.add (r-1) (-1)).path (m-1))
    else (0, 0)

theorem charge_le_two (t : Tree) (m : ℕ) (r : Option ℕ) : (charge t m r).1 ≤ 2 := by
  cases r <;> simp only [charge] <;> split_ifs <;> simp

theorem append_trace (s : State α) (a : α) {n c : ℕ}
    (ht : s.tree.Trace s.last.size n c) :
    let q := charge s.tree s.last.size s.last[a]?
    (s.append a).tree.Trace (s.append a).last.size (n + q.1) (c + q.2) := by
  simp only [append, Std.HashMap.size_insert]
  cases h : s.last[a]? with
  | none =>
    have ha : a ∉ s.last := by rw [Std.HashMap.mem_iff_isSome_getElem?, h]; decide
    rw [ite_eq_right ha, update, charge]
    split
    · exact ht.push 1
    · simp only [← Nat.add_assoc]
      exact (ht.add _ 2 (by omega)).push 1
  | some r =>
    have ha : a ∈ s.last := by rw [Std.HashMap.mem_iff_isSome_getElem?, h]; rfl
    rw [ite_eq_left ha, update, charge]
    split
    · split
      · exact ht.add _ 1 (by omega)
      · simp only [← Nat.add_assoc]
        exact (ht.add _ (-1) (by omega)).add _ 1 (by omega)
    · exact ht

/-- Instrumented version of `run` for the node count model. Its first projection
is the original state. The charges are for analysis, not part of that state. -/
def metered (w : List α) : State α × ℕ × ℕ :=
  w.foldl (fun (s, n, c) a =>
    let q := charge s.tree s.last.size s.last[a]?
    (s.append a, n + q.1, c + q.2)) (empty, 0, 0)

theorem metered_append (w : List α) (a : α) :
    metered (w ++ [a]) =
      let s := (metered w).1
      let q := charge s.tree s.last.size s.last[a]?
      (s.append a, (metered w).2.1 + q.1, (metered w).2.2 + q.2) := by
  simp only [metered, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem metered_state (w : List α) : (metered w).1 = run w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [metered_append, run_append]
    exact congrArg (fun s : State α => s.append a) ih

theorem run_trace (w : List α) :
    (run w).tree.Trace (run w).last.size (metered w).2.1 (metered w).2.2 ∧
      (metered w).2.1 ≤ 2 * w.length := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨.init, Nat.le_refl _⟩
  | append_singleton w a ih =>
    simp only [metered_append, metered_state, run_append, List.length_append, List.length_singleton]
    exact ⟨append_trace (run w) a ih.1,
      by have := charge_le_two (run w).tree (run w).last.size (run w).last[a]?; omega⟩

/-- Bound on tree work over a whole word, with all growth charged, and live
nodes at the end. Apply to any prefix to bound intermediate storage. -/
theorem run_cost (w : List α) :
    let m := (run w).last.size
    (metered w).2.2 ≤ 2 * w.length * ((2*m+1).log2 + 1) + 8*m ∧
      (run w).tree.nodes ≤ 4*m + 1 := by
  obtain ⟨ht, hn⟩ := run_trace w
  exact ⟨ht.bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _), ht.storage⟩

/-- The empty query and the six rows for abcabc, coding a,b,c by 0,1,2. -/
theorem example_rows : (List.range 7).map (fun i => (run ([0,1,2,0,1,2].take i)).query) =
    [(1, none), (1, some 1), (2, some 1), (5, some 1), (13, some 2), (13, some 2), (10, some 2)] := by
  change [ (run ([] : List ℕ)).query, (run [0]).query, (run [0,1]).query, (run [0,1,2]).query,
    (run [0,1,2,0]).query, (run [0,1,2,0,1]).query, (run [0,1,2,0,1,2]).query ] = _
  simp [run, append, empty, Std.HashMap.size_insert, Std.HashMap.getElem_insert]
  decide
end WordLattice.State
