import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Common definitions. Indices in the code start at zero. -/
namespace WordLattice
open Matrix

def gram (n : ℕ) (d : ℕ → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) + (min (d i) (d j) : ℕ)

def diagEntry (n : ℕ) (d : ℕ → ℕ) (i : ℕ) : ℤ :=
  (if i+1 = n then 1 else 2) + (d i : ℤ) - d (i+1)

def diagonal (n : ℕ) (d : ℕ → ℕ) : List ℤ := (List.range n).map (diagEntry n d)

def transfer (h : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![h, -1; 1, 0]

def product (l : List ℤ) : Matrix (Fin 2) (Fin 2) ℤ := (l.map transfer).reverse.prod

def energy {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) : ℤ := x ⬝ᵥ (G *ᵥ x)

def IsMinimum {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (b : ℤ) : Prop :=
  (∀ x, x ≠ 0 → b ≤ energy G x) ∧ ∃ x, x ≠ 0 ∧ energy G x = b

end WordLattice
