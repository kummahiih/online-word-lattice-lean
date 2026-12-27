import WordLattice.DetContinuant
import Mathlib.LinearAlgebra.Matrix.Block

/-!
The rows of the integral basis change take successive differences. We compute
the two sides of the congruence separately to expose the degree gaps.
-/

namespace WordLattice

open Matrix

/-- Row i is eᵢ − eᵢ₊₁, with the second term omitted at the right boundary. -/
def difference (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if i.val + 1 = j.val then 1 else 0)

/-- The change of basis is upper unitriangular over the integers. -/
theorem det_difference (n : ℕ) : (difference n).det = 1 := by
  have ht : (difference n).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [difference, ne_of_gt h, show i.val + 1 ≠ j.val by omega]
  rw [det_of_isUpperTriangular ht]
  simp [difference]

/-- Row action, with zero padding to the right. -/
theorem difference_sum {n : ℕ} (i : Fin n) (f : Fin n → ℤ) :
    ∑ j : Fin n, difference n i j * f j =
      f i - (if hi : i.val + 1 < n then f ⟨i.val + 1, hi⟩ else 0) := by
  simp only [difference, of_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hi : i.val + 1 < n
  · have eq (j : Fin n) : i.val + 1 = j.val ↔ (⟨i.val + 1, hi⟩ : Fin n) = j :=
      by rw [Fin.ext_iff]
    simp [eq, hi]
  · have ne (j : Fin n) : i.val + 1 ≠ j.val := by omega
    simp [ne, hi]

/-- Rows of the integral inverse are suffix sums of coordinate vectors. -/
def cumulative (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i.val ≤ j.val then 1 else 0

/-- Two-sided inverse identities, including the empty and rank-one cases. -/
theorem difference_inverse (n : ℕ) :
    difference n * cumulative n = 1 ∧ cumulative n * difference n = 1 := by
  suffices hi : difference n * cumulative n = 1 from ⟨hi, mul_eq_one_comm.mp hi⟩
  ext i j
  rw [mul_apply, difference_sum i (fun k => cumulative n k j)]
  simp only [cumulative, of_apply, one_apply, Fin.ext_iff]
  split_ifs <;> omega

/-- Taking row differences turns the min matrix into a lower triangular
array whose nonzero part of row i is constant with value dᵢ − dᵢ₊₁. -/
theorem difference_gram (n : ℕ) (d : ℕ → ℕ) (hd : Antitone d) (hz : d n = 0)
    (i j : Fin n) :
    (difference n * gram n d) i j =
      (if i.val = j.val then 1 else 0) - (if i.val + 1 = j.val then 1 else 0) +
      (if j.val ≤ i.val then (d i.val : ℤ) - d (i.val+1) else 0) := by
  rw [mul_apply, difference_sum i (fun k => gram n d k j)]
  simp only [gram, of_apply, Fin.ext_iff]
  by_cases h : i.val+1 < n
  · rw [dite_eq_left h]
    by_cases hji : j.val ≤ i.val
    · rw [min_eq_left (hd hji), min_eq_left (hd (show j.val ≤ i.val + 1 by omega))]
      simp only [ite_eq_left hji]
      omega
    · rw [min_eq_right (hd (show i.val ≤ j.val by omega)),
        min_eq_right (hd (show i.val + 1 ≤ j.val by omega))]
      simp only [ite_eq_right hji]
      omega
  · have hji : j.val ≤ i.val := by omega
    rw [dite_eq_right h, min_eq_left (hd hji), ite_eq_left hji,
      ite_eq_right (show i.val+1 ≠ j.val by omega), show i.val+1 = n by omega, hz]
    simp

/-- Lemma 1, as an equality of integral matrices. -/
theorem difference_congruence (n : ℕ) (d : ℕ → ℕ) (hd : Antitone d) (hz : d n = 0) :
    difference n * gram n d * (difference n)ᵀ = tri n (diagEntry n d) := by
  ext i j
  rw [mul_apply]
  simp only [transpose_apply, mul_comm _ (difference n j _)]
  rw [difference_sum j (fun k => (difference n * gram n d) i k)]
  simp only [difference_gram n d hd hz, tri, of_apply, diagEntry]
  split_ifs <;> omega

/-- Determinant preservation for the tridiagonalization. -/
theorem det_congruence (n : ℕ) (d : ℕ → ℕ) (hd : Antitone d) (hz : d n = 0) :
    (gram n d).det = (tri n (diagEntry n d)).det := by
  rw [← difference_congruence n d hd hz, det_mul, det_mul, det_transpose, det_difference,
      one_mul, mul_one]

/-- The reverse product reads off the determinant of the original Gram. -/
theorem det_gram (n : ℕ) (d : ℕ → ℕ) (hd : Antitone d) (hz : d n = 0) :
    (gram n d).det = product (diagonal n d) 0 0 :=
  (det_congruence n d hd hz).trans (det_tri _ _)

end WordLattice
