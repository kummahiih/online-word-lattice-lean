import WordLattice.Tree
import Std.Data.HashMap.Lemmas

/-! Executable append. The state contains only column heights and a summary tree. -/
namespace WordLattice

structure State (α : Type*) [DecidableEq α] [Hashable α] where
  last : Std.HashMap α ℕ
  tree : Tree

namespace State
variable {α : Type*} [DecidableEq α] [Hashable α]

def empty : State α := ⟨∅, Tree.empty⟩

def update (t : Tree) (m : ℕ) : Option ℕ → Tree
  | none => (if m = 0 then t else t.add (m-1) 2).push m 1
  | some r =>
    if r < m then
      (if r = 0 then t else t.add (r-1) (-1)).add (m-1) 1
    else t

def append (s : State α) (a : α) : State α :=
  let m := s.last.size
  ⟨s.last.insert a m, update s.tree m s.last[a]?⟩

def run (w : List α) : State α := w.foldl append empty

theorem run_append (w : List α) (a : α) :
    run (w ++ [a]) = (run w).append a := by simp [run]

def query (s : State α) : ℤ × Option ℤ := (s.tree.det, s.tree.minimum)

/-- For a minimum-only stream one can discard both the tree and the height values. -/
def nextMinimum (s : State α) (a : α) : ℤ := if a ∈ s.last then 2 else 1

end State
end WordLattice
