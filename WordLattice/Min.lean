import WordLattice.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Integral energy and the first minimum.
Indices start at zero, so the prefix ending at `k` contains `k + 1` entries. -/

namespace WordLattice
open Matrix

variable {n : ℕ}

/-- The drop in outgoing degree after row `k`, with terminal degree padded by zero. -/
def dropAt (d : ℕ → ℕ) (k : ℕ) : ℤ := (d k : ℤ) - d (k+1)

/-- Prefix including the coordinate at `k`. -/
def prefixSum (x : Fin n → ℤ) (k : Fin n) : ℤ :=
  ∑ i, if i ≤ k then x i else 0

private theorem min_expansion {d : ℕ → ℕ} (hd : Antitone d) (hz : d n = 0)
    (i j : Fin n) :
    (↑(min (d i) (d j)) : ℤ) =
      ∑ k : Fin n, if i ≤ k ∧ j ≤ k then dropAt d k else 0 := by
  let m := max i.val j.val
  let f := fun k => (d (max m k) : ℤ)
  have he : min (d i) (d j) = d m := by
    rcases le_total i.val j.val with h | h
    · simp [m, max_eq_right h, min_eq_right (hd h)]
    · simp [m, max_eq_left h, min_eq_left (hd h)]
  have hm : m ≤ n := by unfold m; omega
  calc
    _ = f 0 - f n := by simp [he, f, max_eq_right hm, hz]
    _ = ∑ k : Fin n, (f k - f (k.val + 1)) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => f k - f (k+1)), Finset.sum_range_sub']
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      split
      · have hk : m ≤ k.val := by unfold m; omega
        simp [f, max_eq_right hk, max_eq_right (Nat.le_succ_of_le hk), dropAt]
      · have hk : k.val+1 ≤ m := by unfold m; omega
        simp [f, max_eq_left hk, max_eq_left (Nat.le_of_succ_le hk)]

/-- Lemma 1. The energy of the original Gram in integral coordinates. -/
theorem gram_energy (d : ℕ → ℕ) (hd : Antitone d) (hz : d n = 0) (x : Fin n → ℤ) :
    energy (gram n d) x =
      (∑ i, x i ^ 2) + ∑ k : Fin n, dropAt d k * prefixSum x k ^ 2 := by
  simp only [energy, mulVec, dotProduct, gram, of_apply, add_mul, Finset.sum_add_distrib,
    mul_add, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    pow_two, min_expansion hd hz]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum, prefixSum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases hi : i ≤ k <;> by_cases hj : j ≤ k <;> simp [hi, hj]
  ring

/-- Original coordinate vectors. -/
def axis (i : Fin n) : Fin n → ℤ := Pi.single i 1

theorem energy_neg (G : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) :
    energy G (-x) = energy G x := by rw [energy, mulVec_neg, neg_dotProduct_neg, energy]

theorem gram_coordinate (d : ℕ → ℕ) (i : Fin n) (a : ℤ) :
    energy (gram n d) (Pi.single i a) = (1 + (d i : ℤ)) * a ^ 2 := by
  rw [energy, single_dotProduct, mulVec, dotProduct_single]
  simp [gram]
  ring

theorem gram_axis (d : ℕ → ℕ) (i : Fin n) :
    energy (gram n d) (axis i) = 1 + (d i : ℤ) := by
  simp [axis, gram_coordinate]

theorem gram_diff (d : ℕ → ℕ) (hd : Antitone d) {i j : Fin n} (h : i < j) :
    energy (gram n d) (axis i - axis j) = 2 + (d i : ℤ) - d j := by
  simp only [axis, energy, mulVec_sub, sub_dotProduct, dotProduct_sub, single_dotProduct,
    mulVec, dotProduct_single, gram, of_apply, h.ne, h.ne', min_self, ite_true, ite_false,
    min_eq_left (hd h.le), min_eq_right (hd h.le)]
  ring

theorem gram_sum (d : ℕ → ℕ) {i j : Fin n} (h : i ≠ j) :
    energy (gram n d) (axis i + axis j) =
      2 + (d i : ℤ) + d j + 2 * ↑(min (d i) (d j)) := by
  simp only [axis, energy, mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct,
    mulVec, dotProduct_single, gram, of_apply, h, h.symm, min_self, ite_true, ite_false,
    min_comm (d j) (d i)]
  ring

private theorem drop_nonneg {d : ℕ → ℕ} (hd : Antitone d) (k : ℕ) :
    0 ≤ dropAt d k := by
  have h : d (k+1) ≤ d k := hd (Nat.le_succ k)
  unfold dropAt
  omega

theorem gram_euclidean_bound (d : ℕ → ℕ) (hd : Antitone d) (hz : d n = 0)
    (x : Fin n → ℤ) : (∑ i, x i ^ 2) ≤ energy (gram n d) x := by
  rw [gram_energy d hd hz]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun k _ => mul_nonneg (drop_nonneg hd _) (sq_nonneg _))

theorem first_nonzero {x : Fin n → ℤ} (hx : x ≠ 0) :
    ∃ i, x i ≠ 0 ∧ ∀ j, x j ≠ 0 → i ≤ j := by
  let s := Finset.univ.filter fun i => x i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  exact ⟨s.min' hs, (Finset.mem_filter.mp (s.min'_mem hs)).2, fun j hj =>
    s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩

private theorem prefix_first {x : Fin n → ℤ} {i : Fin n}
    (hi : ∀ j, x j ≠ 0 → i ≤ j) : prefixSum x i = x i := by
  unfold prefixSum
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    split
    · by_contra hj
      exact hji (le_antisymm (by assumption) (hi j hj))
    · rfl
  · simp

theorem just_one {x : Fin n → ℤ} {i : Fin n}
    (h : ¬∃ j, j ≠ i ∧ x j ≠ 0) : x = Pi.single i (x i) := by
  funext j
  by_cases hj : j = i
  · simp [hj]
  rw [Pi.single_eq_of_ne hj]
  by_contra hn
  exact h ⟨j, hj, hn⟩

private theorem pair_bound (x : Fin n → ℤ) {i j : Fin n} (h : i ≠ j) :
    x i ^ 2 + x j ^ 2 ≤ ∑ k, x k ^ 2 := by
  rw [← Finset.sum_pair (f := fun k => x k ^ 2) h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

private theorem diagonal_bound {d : ℕ → ℕ} (hd : Antitone d) (hz : d n = 0)
    (b : ℤ) (hb : IsLeast {x | x ∈ diagonal n d} b)
    (x : Fin n → ℤ) (hx : x ≠ 0) : b ≤ energy (gram n d) x := by
  have bound (k : ℕ) (hk : k < n) : b ≤ diagEntry n d k :=
    hb.2 (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
  obtain ⟨i, hi, hfirst⟩ := first_nonzero hx
  have hsq : 1 ≤ x i ^ 2 := by have := sq_pos_of_ne_zero hi; omega
  by_cases hs : ∃ j, j ≠ i ∧ x j ≠ 0
  · obtain ⟨j, hji, hj⟩ := hs
    have hij := hfirst j hj
    have hne : i.val + 1 ≠ n := by omega
    have he := bound i i.isLt
    rw [diagEntry, ite_eq_right hne] at he
    have hx2 := pair_bound x hji
    have hj2 := sq_pos_of_ne_zero hj
    have hterm : dropAt d i * prefixSum x i ^ 2 ≤
        ∑ k : Fin n, dropAt d k * prefixSum x k ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin n => dropAt d k * prefixSum x k ^ 2)
        (fun k _ => mul_nonneg (drop_nonneg hd _) (sq_nonneg _)) (Finset.mem_univ i)
    rw [prefix_first hfirst] at hterm
    have hval := mul_le_mul_of_nonneg_left hsq (drop_nonneg hd i)
    rw [mul_one] at hval
    rw [gram_energy d hd hz]
    change b ≤ 2 + (d i : ℤ) - d (i.val+1) at he
    have : b ≤ 2 + dropAt d i := by unfold dropAt; omega
    omega
  · have hi' := i.isLt
    have hn : n - 1 + 1 = n := by omega
    have hdm := hd (show i.val ≤ n-1 by omega)
    have he := bound (n-1) (by omega)
    rw [diagEntry, ite_eq_left hn, hn, hz] at he
    have hval := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 1 + (d i : ℤ) by omega)
    rw [mul_one] at hval
    rw [just_one hs, gram_coordinate]
    omega

/-- Each diagonal entry has an explicit nonzero witness in the original coordinates. -/
theorem attain_entry (d : ℕ → ℕ) (hd : Antitone d) (hz : d n = 0)
    (i : ℕ) (hi : i < n) :
    ∃ x, x ≠ 0 ∧ energy (gram n d) x = diagEntry n d i := by
  let u : Fin n := ⟨i, hi⟩
  by_cases h : i+1 = n
  · refine ⟨axis u, ?_, ?_⟩
    · intro he
      simpa [axis] using congrFun he u
    · rw [gram_axis, diagEntry, ite_eq_left h, h, hz]
      simp [u]
  · let v : Fin n := ⟨i+1, by omega⟩
    have huv : u < v := by simp [u, v]
    refine ⟨axis u - axis v, ?_, ?_⟩
    · intro he
      simpa [axis, Pi.single_eq_of_ne huv.ne] using congrFun he u
    · rw [gram_diff d hd huv, diagEntry, ite_eq_right h]

/-- Theorem 1. The empty diagonal has no least element, so no rank restriction is needed. -/
theorem gram_minimum (n : ℕ) (d : ℕ → ℕ) (hd : Antitone d) (hz : d n = 0)
    (b : ℤ) (hb : IsLeast {x | x ∈ diagonal n d} b) : IsMinimum (gram n d) b := by
  refine ⟨diagonal_bound hd hz b hb, ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (show b ∈ diagonal n d from hb.1)
  exact attain_entry d hd hz i (List.mem_range.mp hi)

/-- Explicit rank-one instance. -/
theorem gram_minimum_one (d : ℕ → ℕ) (hd : Antitone d) (hz : d 1 = 0) :
    IsMinimum (gram 1 d) (1 + (d 0 : ℤ)) := by
  apply gram_minimum 1 d hd hz
  have he : diagonal 1 d = [1 + (d 0 : ℤ)] := by
    simp [diagonal, List.range_succ, diagEntry, hz]
  rw [he]
  exact ⟨by simp, fun t ht => le_of_eq (List.mem_singleton.mp ht).symm⟩

end WordLattice
