import WordLattice.Basic

/-!
A perfect binary tree with an occupied prefix of leaves. The indices in this module
are zero-based. Only the logical invariant mentions a list of active diagonal entries.
The data structure stores the individual entries at the leaves and caches the
capacity and the two interval summaries at internal nodes.
-/

namespace WordLattice

/-- Strict storage prevents a cached matrix product from becoming a function
that recomputes earlier matrix entries when a query forces it. -/
structure Block where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Block.mat (x : Block) : Matrix (Fin 2) (Fin 2) ℤ := !![x.a, x.b; x.c, x.d]

def pack (m : Matrix (Fin 2) (Fin 2) ℤ) : Block := ⟨m 0 0, m 0 1, m 1 0, m 1 1⟩

@[simp] theorem pack_mat (x : Block) : pack x.mat = x := rfl

@[simp] theorem mat_pack (m : Matrix (Fin 2) (Fin 2) ℤ) : (pack m).mat = m := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

structure Summary where
  block : Block
  low : Option ℤ

namespace Summary

def combineMin : Option ℤ → Option ℤ → Option ℤ
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

/-- A later interval acts on the left of the earlier one. -/
def join (a b : Summary) : Summary :=
  ⟨pack (b.block.mat * a.block.mat), combineMin a.low b.low⟩

def spec (xs : List ℤ) : Summary := ⟨pack (product xs), xs.min?⟩

theorem min_append (xs ys : List ℤ) :
    (xs ++ ys).min? = combineMin xs.min? ys.min? := by
  induction xs with
  | nil => simp [combineMin]
  | cons x xs ih =>
    rw [List.cons_append, List.min?_cons, List.min?_cons, ih]
    cases xs.min? <;> cases ys.min? <;> simp [combineMin, min_assoc]

theorem spec_append (xs ys : List ℤ) :
    spec (xs ++ ys) = (spec xs).join (spec ys) := by
  simp only [spec, join, mat_pack, product, List.map_append, List.reverse_append, List.prod_append,
    min_append]

theorem join_assoc (a b c : Summary) :
    (a.join b).join c = a.join (b.join c) := by
  simp only [join, mat_pack, mul_assoc]
  cases a.low <;> cases b.low <;> cases c.low <;> simp [combineMin, min_assoc]

theorem empty_join (a : Summary) : (spec []).join a = a := by
  simp [spec, product, join, combineMin]

theorem join_empty (a : Summary) : a.join (spec []) = a := by
  cases a with
  | mk m l => cases l <;> simp [spec, product, join, combineMin]

end Summary

inductive Tree where
  | leaf (entry : Option ℤ)
  | node (left right : Tree) (width : ℕ) (cache : Summary)

namespace Tree

def empty : Tree := .leaf none

def capacity : Tree → ℕ
  | .leaf _ => 1
  | .node _ _ w _ => w

def summary : Tree → Summary
  | .leaf none => ⟨pack 1, none⟩
  | .leaf (some x) => ⟨pack (transfer x), some x⟩
  | .node _ _ _ a => a

def det (t : Tree) : ℤ := t.summary.block.a
def minimum (t : Tree) : Option ℤ := t.summary.low

def join (l r : Tree) : Tree :=
  .node l r (l.capacity + r.capacity) (l.summary.join r.summary)

@[simp] theorem capacity_join (l r : Tree) :
    (l.join r).capacity = l.capacity + r.capacity := rfl

@[simp] theorem summary_join (l r : Tree) :
    (l.join r).summary = l.summary.join r.summary := rfl

/-- Equal capacities give balance. The second subtree can be occupied only when
the first one is full. Using `join` here also specifies every cached value. -/
inductive Valid : Tree → List ℤ → Prop where
  | vacant : Valid (.leaf none) []
  | single (x : ℤ) : Valid (.leaf (some x)) [x]
  | branch {l r : Tree} {xs ys : List ℤ} (left : Valid l xs) (right : Valid r ys)
      (equal : l.capacity = r.capacity) (packed : xs.length = l.capacity ∨ ys = []) :
      Valid (l.join r) (xs ++ ys)

theorem valid_empty : empty.Valid [] := .vacant

variable {t : Tree} {xs : List ℤ}

theorem Valid.capacity_pos (ht : t.Valid xs) : 0 < t.capacity := by
  induction ht with
  | vacant | single => exact Nat.zero_lt_one
  | branch => rw [capacity_join]; omega

theorem Valid.length_le (ht : t.Valid xs) : xs.length ≤ t.capacity := by
  induction ht with
  | vacant | single => simp [capacity]
  | branch => rw [List.length_append, capacity_join]; omega

theorem Valid.summary (ht : t.Valid xs) : t.summary = Summary.spec xs := by
  induction ht with
  | vacant | single => simp [Tree.summary, Summary.spec, product]
  | branch _ _ _ _ ihl ihr => rw [summary_join, ihl, ihr, Summary.spec_append]

theorem Valid.det (ht : t.Valid xs) : t.det = product xs 0 0 := by
  rw [Tree.det, ht.summary]; rfl

theorem Valid.minimum (ht : t.Valid xs) : t.minimum = xs.min? := by
  rw [Tree.minimum, ht.summary]; rfl

/-- Edit a leaf, rebuilding only nodes on the search path.
Callers prove their index is strictly below capacity. -/
def edit (t : Tree) (i : ℕ) (f : Option ℤ → Option ℤ) : Tree :=
  match t with
  | .leaf a => .leaf (f a)
  | .node l r _ _ =>
    if i < l.capacity then join (l.edit i f) r
    else join l (r.edit (i - l.capacity) f)

theorem edit_join (l r : Tree) (i : ℕ) (f : Option ℤ → Option ℤ) :
    (l.join r).edit i f =
      if i < l.capacity then join (l.edit i f) r else join l (r.edit (i - l.capacity) f) := by
  rw [join, edit]

theorem Valid.capacity_edit (ht : t.Valid xs) (i : ℕ) (f : Option ℤ → Option ℤ) :
    (t.edit i f).capacity = t.capacity := by
  induction ht generalizing i with
  | vacant | single => rfl
  | branch _ _ _ _ ihl ihr =>
    rw [edit_join]
    split <;> simp [ihl, ihr]

private theorem modify_left (xs ys : List ℤ) (i : ℕ) (f : ℤ → ℤ) (hi : i < xs.length) :
    (xs ++ ys).modify i f = xs.modify i f ++ ys := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [ih i (by simpa using hi)]

private theorem modify_right (xs ys : List ℤ) (i : ℕ) (f : ℤ → ℤ) (hi : xs.length ≤ i) :
    (xs ++ ys).modify i f = xs ++ ys.modify (i - xs.length) f := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp at hi
    | succ i => simp [ih i (by simpa using hi)]

theorem Valid.modify (ht : t.Valid xs) (i : ℕ) (f : ℤ → ℤ) (hi : i < xs.length) :
    (t.edit i (Option.map f)).Valid (xs.modify i f) := by
  induction ht generalizing i with
  | vacant => simp at hi
  | single x =>
    have : i = 0 := by simpa using hi
    subst i
    exact .single (f x)
  | @branch l r xs ys hl hr he hp ihl ihr =>
    rw [List.length_append] at hi
    rw [edit_join]
    split
    · have hix : i < xs.length := by
        rcases hp with hx | rfl
        · omega
        · simpa using hi
      rw [modify_left xs ys i f hix]
      exact .branch (ihl i hix) hr (by rw [hl.capacity_edit, he])
        (by rw [List.length_modify, hl.capacity_edit]; exact hp)
    · have hx : xs.length = l.capacity := by
        have := hl.length_le
        rcases hp with hx | rfl
        · exact hx
        · simp at hi; omega
      rw [modify_right xs ys i f (by omega), hx]
      exact .branch hl (ihr _ (by omega)) (by rw [hr.capacity_edit, he]) (.inl hx)

def add (t : Tree) (i : ℕ) (delta : ℤ) : Tree := t.edit i (Option.map (· + delta))

theorem Valid.add (ht : t.Valid xs) (i : ℕ) (delta : ℤ) (hi : i < xs.length) :
    (t.add i delta).Valid (xs.modify i (· + delta)) := ht.modify i _ hi

/-- The first unused leaf may coincide with the boundary between the two children. -/
theorem Valid.insert (ht : t.Valid xs) (h : ℤ) (hs : xs.length < t.capacity) :
    (t.edit xs.length (fun _ => some h)).Valid (xs ++ [h]) := by
  induction ht with
  | vacant => exact .single h
  | single => simp [capacity] at hs
  | @branch l r xs ys hl hr he hp ihl ihr =>
    rw [capacity_join, List.length_append] at hs
    rw [edit_join, List.length_append]
    split
    · have hy : ys = [] := hp.resolve_left (by omega)
      subst ys
      simp only [List.length_nil, Nat.add_zero, List.append_nil] at *
      have hjoin := Valid.branch (ihl (by omega)) hr (by rw [hl.capacity_edit, he]) (.inr rfl)
      rw [List.append_nil] at hjoin
      exact hjoin
    · have hx : xs.length = l.capacity := by
        have := hl.length_le
        rcases hp with hx | rfl
        · exact hx
        · simp only [List.length_nil, Nat.add_zero] at *; omega
      rw [List.append_assoc, show xs.length + ys.length - l.capacity = ys.length by omega]
      exact .branch hl (ihr (by omega)) (by rw [hr.capacity_edit, he]) (.inl hx)

/-- Recompute all caches from the leaves. With `clear = true`, build an equally
large blank tree. Neither branch materialises the list of diagonal values. -/
def rebuild (t : Tree) (clear : Bool) : Tree :=
  match t with
  | .leaf x => .leaf (if clear then none else x)
  | .node l r _ _ => join (l.rebuild clear) (r.rebuild clear)

theorem rebuild_join (l r : Tree) (clear : Bool) :
    (l.join r).rebuild clear = join (l.rebuild clear) (r.rebuild clear) := by
  rw [join, rebuild]

theorem Valid.capacity_rebuild (ht : t.Valid xs) (clear : Bool) :
    (t.rebuild clear).capacity = t.capacity := by
  induction ht with
  | vacant | single => rfl
  | branch _ _ _ _ ihl ihr => rw [rebuild_join, capacity_join, capacity_join, ihl, ihr]

theorem Valid.rebuild (ht : t.Valid xs) : (t.rebuild false).Valid xs := by
  induction ht with
  | vacant => exact .vacant
  | single x => exact .single x
  | branch hl hr he hp ihl ihr =>
    rw [rebuild_join]
    exact .branch ihl ihr (by rw [hl.capacity_rebuild, hr.capacity_rebuild, he])
      (by rw [hl.capacity_rebuild]; exact hp)

theorem Valid.clear (ht : t.Valid xs) : (t.rebuild true).Valid [] := by
  induction ht with
  | vacant | single => exact .vacant
  | branch hl hr he hp ihl ihr =>
    rw [rebuild_join]
    exact .branch ihl ihr (by rw [hl.capacity_rebuild, hr.capacity_rebuild, he]) (.inr rfl)

def grow (t : Tree) : Tree := join (t.rebuild false) (t.rebuild true)

theorem Valid.grow (ht : t.Valid xs) : t.grow.Valid xs := by
  have h := Valid.branch ht.rebuild ht.clear (by rw [ht.capacity_rebuild, ht.capacity_rebuild])
    (.inr rfl)
  rw [List.append_nil] at h
  exact h

theorem Valid.capacity_grow (ht : t.Valid xs) : t.grow.capacity = 2 * t.capacity := by
  rw [Tree.grow, capacity_join, ht.capacity_rebuild, ht.capacity_rebuild, two_mul]

/-- At a capacity boundary, double before installing the new last entry. -/
def push (t : Tree) (m : ℕ) (h : ℤ) : Tree :=
  (if m = t.capacity then t.grow else t).edit m (fun _ => some h)

theorem Valid.push (ht : t.Valid xs) (h : ℤ) : (t.push xs.length h).Valid (xs ++ [h]) := by
  unfold Tree.push
  split
  · apply ht.grow.insert
    rw [ht.capacity_grow]
    have := ht.capacity_pos
    omega
  · apply ht.insert
    have := ht.length_le
    omega

end Tree
end WordLattice
