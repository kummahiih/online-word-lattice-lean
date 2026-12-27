import WordLattice.Tree

/-!
Cost model for the functional tree. One unit is the construction of a leaf or an
internal node, including its fixed-size summary and capacity. We charge every
node built in either traversal of a growth step, even if a compiler could reuse
it. This is a count in an algebraic model. It excludes dictionary operations,
memory reclamation, output, and the varying cost of arithmetic on large integers.
-/

namespace WordLattice.Tree

/-- Nodes in the live tree. Also the work of one traversal by `rebuild`. -/
def nodes : Tree → ℕ
  | .leaf _ => 1
  | .node l r _ _ => l.nodes + r.nodes + 1

/-- One new leaf and one node per ancestor, following the branches in `edit`. -/
def path (t : Tree) (i : ℕ) : ℕ :=
  match t with
  | .leaf _ => 1
  | .node l r _ _ =>
    (if i < l.capacity then l.path i else r.path (i - l.capacity)) + 1

/-- On growth, two rebuilds and a join precede the edit. -/
def pushCost (t : Tree) (m : ℕ) : ℕ :=
  if m = t.capacity then t.nodes + t.nodes + 1 + t.grow.path m else t.path m

variable {t : Tree} {xs : List ℤ} {m n c : ℕ}

theorem Valid.nodes (ht : t.Valid xs) : t.nodes + 1 = 2 * t.capacity := by
  induction ht with
  | vacant | single => rfl
  | @branch l r xs ys hl hr he hp ihl ihr =>
    rw [capacity_join]
    change l.nodes + r.nodes + 1 + 1 = _
    omega

theorem Valid.path (ht : t.Valid xs) (i : ℕ) :
    t.path i = t.capacity.log2 + 1 := by
  induction ht generalizing i with
  | vacant | single => rfl
  | @branch l r xs ys hl hr he hp ihl ihr =>
    rw [capacity_join, he, ← two_mul, Nat.log2_two_mul (Nat.ne_of_gt hr.capacity_pos)]
    change (if i < l.capacity then l.path i else r.path (i - l.capacity)) + 1 = _
    rw [ihl, ihr, he, ite_self]

theorem Valid.capacity_add (ht : t.Valid xs) (i : ℕ) (d : ℤ) :
    (t.add i d).capacity = t.capacity := ht.capacity_edit i _

theorem Valid.capacity_push (ht : t.Valid xs) (m : ℕ) (h : ℤ) :
    (t.push m h).capacity = if m = t.capacity then 2 * t.capacity else t.capacity := by
  unfold Tree.push
  split
  · rw [ht.grow.capacity_edit, ht.capacity_grow]
  · rw [ht.capacity_edit]

/-- At most four units per added slot pay for the entire growth step. -/
theorem Valid.push_charge (ht : t.Valid xs) (m : ℕ) (h : ℤ) :
    t.pushCost m + 4 * t.capacity ≤
      (t.push m h).capacity.log2 + 1 + 4 * (t.push m h).capacity := by
  rw [ht.capacity_push, pushCost]
  split
  · rw [ht.grow.path, ht.capacity_grow]
    have := ht.nodes
    omega
  · rw [ht.path]

/-- A trace records the resulting tree, its occupied length, the number of
elementary edits (`add` or `push`), and the cumulative node construction count.
The initial vacant leaf is free. -/
inductive Trace : Tree → ℕ → ℕ → ℕ → Prop where
  | init : Trace empty 0 0 0
  | add {t : Tree} {m n c : ℕ} (tr : Trace t m n c) (i : ℕ) (d : ℤ) (hi : i < m) :
      Trace (t.add i d) m (n+1) (c + t.path i)
  | push {t : Tree} {m n c : ℕ} (tr : Trace t m n c) (h : ℤ) :
      Trace (t.push m h) (m+1) (n+1) (c + t.pushCost m)

theorem Trace.valid (tr : Trace t m n c) : ∃ xs, t.Valid xs ∧ xs.length = m := by
  induction tr with
  | init => exact ⟨[], valid_empty, rfl⟩
  | add tr i d hi ih =>
    obtain ⟨xs, ht, rfl⟩ := ih
    exact ⟨_, ht.add i d hi, List.length_modify ..⟩
  | push tr h ih =>
    obtain ⟨xs, ht, rfl⟩ := ih
    exact ⟨_, ht.push h, by simp⟩

private theorem log2_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : a.log2 ≤ b.log2 :=
  (Nat.le_log2 (by omega : b ≠ 0)).2 ((Nat.log2_self_le (Nat.ne_of_gt ha)).trans hab)

/-- Doubling at full capacity bounds both space and cumulative growth work. -/
theorem Trace.amortized (tr : Trace t m n c) :
    t.capacity ≤ 2 * m + 1 ∧ c + 4 ≤ n * (t.capacity.log2 + 1) + 4 * t.capacity := by
  induction tr with
  | init => exact ⟨by decide, by decide⟩
  | add tr i d hi ih =>
    obtain ⟨xs, ht, _⟩ := tr.valid
    rw [ht.capacity_add, ht.path]
    refine ⟨ih.1, ?_⟩
    rw [Nat.succ_mul]
    omega
  | @push t m n c tr h ih =>
    obtain ⟨xs, ht, _⟩ := tr.valid
    constructor
    · rw [ht.capacity_push]
      split <;> omega
    · have hcap : t.capacity ≤ (t.push m h).capacity := by
        rw [ht.capacity_push]; split <;> omega
      have hlog := Nat.mul_le_mul_left n (Nat.add_le_add_right
        (log2_mono ht.capacity_pos hcap) 1)
      have := ht.push_charge m h
      rw [Nat.succ_mul]
      omega

theorem Trace.bound (tr : Trace t m n c) : c ≤ n * ((2*m+1).log2 + 1) + 8*m := by
  obtain ⟨xs, ht, _⟩ := tr.valid
  obtain ⟨hs, hc⟩ := tr.amortized
  have := Nat.mul_le_mul_left n (Nat.add_le_add_right (log2_mono ht.capacity_pos hs) 1)
  omega

theorem Trace.storage (tr : Trace t m n c) : t.nodes ≤ 4*m + 1 := by
  obtain ⟨xs, ht, _⟩ := tr.valid
  have := tr.amortized.1
  have := ht.nodes
  omega

end WordLattice.Tree
