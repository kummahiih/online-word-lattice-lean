import WordLattice.Basic

/-!
A continuant identity over ℤ. Every leading principal section uses the same
function `h`, including at its last index. The endpoint correction in the
word formula is made once, before taking any sections.
-/

namespace WordLattice

open Matrix

/-- Tridiagonal matrix with both adjacent bands equal to −1. -/
def tri (n : ℕ) (h : ℕ → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i.val = j.val then h i.val
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0

private theorem double_sign (n : ℕ) : (-1 : ℤ) ^ (n + n) = 1 := by
  rw [← two_mul, pow_mul]
  simp

private theorem det_last_column {n : ℕ} (a : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hz : ∀ i : Fin n, a i.castSucc (Fin.last n) = 0) :
    a.det = a (Fin.last n) (Fin.last n) * (a.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [det_succ_column a (Fin.last n), Fin.sum_univ_castSucc]
  simp [hz]

/-- The subdiagonal cofactor's minor has just one nonzero entry in its last column. -/
private theorem det_off_minor (n : ℕ) (h : ℕ → ℤ) :
    ((tri (n+2) h).submatrix Fin.castSucc (Fin.last n).castSucc.succAbove).det =
      -(tri n h).det := by
  rw [det_last_column]
  · have hs : (Fin.last n).castSucc.succAbove (Fin.last n) = (Fin.last n).succ :=
      Fin.succAbove_castSucc_self _
    have ht :
        (((tri (n+2) h).submatrix Fin.castSucc (Fin.last n).castSucc.succAbove).submatrix
            Fin.castSucc Fin.castSucc) = tri n h := by
      ext i j
      rw [submatrix_apply, submatrix_apply,
        Fin.succAbove_castSucc_of_lt _ _ (Fin.castSucc_lt_last j)]
      rfl
    rw [ht, submatrix_apply, hs]
    simp [tri]
  · intro i
    rw [submatrix_apply, Fin.succAbove_castSucc_self]
    simp only [tri, of_apply, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
    split_ifs <;> omega

/-- Expand the last row, then the minor of its off-diagonal entry. -/
theorem continuant (n : ℕ) (h : ℕ → ℤ) :
    (tri (n+2) h).det = h (n+1) * (tri (n+1) h).det - (tri n h).det := by
  have far (i : Fin n) : tri (n+2) h (Fin.last (n+1)) i.castSucc.castSucc = 0 := by
    simp only [tri, of_apply, Fin.val_castSucc, Fin.val_last]
    split_ifs <;> omega
  have near : tri (n+2) h (Fin.last (n+1)) (Fin.last n).castSucc = -1 := by
    simp [tri]
  have corner : tri (n+2) h (Fin.last (n+1)) (Fin.last (n+1)) = h (n+1) := by
    simp [tri]
  have s : (-1 : ℤ) ^ (n+1+n) = -1 := by
    rw [show n+1+n = n+n+1 by omega, pow_succ, double_sign, one_mul]
  rw [det_succ_row _ (Fin.last (n+1)), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [far, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, near, corner,
    Fin.val_castSucc, Fin.val_last, Fin.succAbove_last, double_sign, s, det_off_minor]
  have ht : (tri (n+2) h).submatrix Fin.castSucc Fin.castSucc = tri (n+1) h := rfl
  rw [ht]
  simp [sub_eq_add_neg, add_comm]

private theorem product_step (h : ℕ → ℤ) (n : ℕ) :
    product ((List.range (n+1)).map h) = transfer (h n) * product ((List.range n).map h) := by
  simp [product, List.range_succ]

/-- The first column holds consecutive continuants, in decreasing index order. -/
theorem continuant_pair (h : ℕ → ℤ) (n : ℕ) :
    product ((List.range (n+1)).map h) 0 0 = (tri (n+1) h).det ∧
    product ((List.range (n+1)).map h) 1 0 = (tri n h).det := by
  induction n with
  | zero => simp [product, List.range_succ, transfer, tri]
  | succ n ih =>
    rw [product_step h (n+1), continuant n h]
    simp [Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2, transfer, sub_eq_add_neg]

/-- The determinant, including the empty determinant, is the leading entry
of the product of transfer matrices in reverse order. -/
theorem det_tri (n : ℕ) (h : ℕ → ℤ) :
    (tri n h).det = product ((List.range n).map h) 0 0 := by
  cases n with
  | zero => simp [product]
  | succ n => exact (continuant_pair h n).1.symm

end WordLattice
