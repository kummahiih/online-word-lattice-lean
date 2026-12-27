import WordLattice.MinRoots
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! Root blocks. A type A lattice of rank r is specified by its Gram in the
standard basis of differences from a common anchor in the zero-sum sublattice
of ℤ^(r+1). The Gram in that basis is the identity plus the all-ones matrix. -/
namespace WordLattice
open Matrix
variable {n r : ℕ}

/-- Root vectors involving only coordinates of a fixed degree. Differences
use both orders of the pair, which accounts for both signs. -/
def rootBlock (d : ℕ → ℕ) (k : ℕ) : Set (Fin n → ℤ) := {x |
  (k = 1 ∧ ∃ i : Fin n, d i = k ∧ (x = axis i ∨ x = -axis i)) ∨
  (∃ i j : Fin n, i ≠ j ∧ d i = k ∧ d j = k ∧ x = axis i - axis j)}

theorem rootShape_iff_block (d : ℕ → ℕ) (x : Fin n → ℤ) :
    RootShape d x ↔ ∃ k, x ∈ rootBlock d k := by
  constructor
  · rintro (⟨i, hi, hx⟩ | ⟨i, j, hij, he, rfl | rfl⟩)
    · exact ⟨1, Or.inl ⟨rfl, i, hi, hx⟩⟩
    · exact ⟨d i, Or.inr ⟨i, j, hij.ne, rfl, he.symm, rfl⟩⟩
    · exact ⟨d i, Or.inr ⟨j, i, hij.ne', he.symm, rfl, neg_sub ..⟩⟩
  · rintro ⟨k, (⟨rfl, i, hi, hx⟩ | ⟨i, j, hij, hi, hj, rfl⟩)⟩
    · exact Or.inl ⟨i, hi, hx⟩
    right
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, hi.trans hj.symm, Or.inl rfl⟩
    · exact ⟨j, i, h, hj.trans hi.symm, Or.inr (neg_sub ..).symm⟩

theorem rootBlock_zero (d : ℕ → ℕ) (hu : ∀ i j : Fin n, d i = 0 → d j = 0 → i = j) :
    rootBlock (n := n) d 0 = ∅ := by
  ext x
  constructor
  · rintro (⟨h, _⟩ | ⟨i, j, hij, hi, hj, _⟩)
    · cases h
    · exact (hij (hu i j hi hj)).elim
  · intro h
    cases h

def pairing (d : ℕ → ℕ) (x y : Fin n → ℤ) : ℤ := x ⬝ᵥ (gram n d *ᵥ y)

private theorem pairing_axis (d : ℕ → ℕ) (i j : Fin n) :
    pairing d (axis i) (axis j) =
      (if i = j then 1 else 0) + (min (d i) (d j) : ℕ) := by
  rw [pairing, axis, axis, single_dotProduct, mulVec, dotProduct_single, mul_one, one_mul]
  rfl

private theorem pairing_sub_left (d : ℕ → ℕ) (x y z : Fin n → ℤ) :
    pairing d (x - y) z = pairing d x z - pairing d y z := by
  simp only [pairing, sub_dotProduct]

private theorem pairing_sub_right (d : ℕ → ℕ) (x y z : Fin n → ℤ) :
    pairing d x (y - z) = pairing d x y - pairing d x z := by
  simp only [pairing, mulVec_sub, dotProduct_sub]

private theorem pairing_neg_left (d : ℕ → ℕ) (x y : Fin n → ℤ) :
    pairing d (-x) y = -pairing d x y := by
  simp only [pairing, neg_dotProduct]

private theorem pairing_neg_right (d : ℕ → ℕ) (x y : Fin n → ℤ) :
    pairing d x (-y) = -pairing d x y := by
  simp only [pairing, mulVec_neg, dotProduct_neg]

/-- Every pair of roots from distinct blocks has zero inner product. -/
theorem rootBlock_orthogonal {d : ℕ → ℕ} {a b : ℕ} {x y : Fin n → ℤ}
    (hne : a ≠ b) (hx : x ∈ rootBlock d a) (hy : y ∈ rootBlock d b) :
    pairing d x y = 0 := by
  have mixed (i j : Fin n) (hi : d i = a) (hj : d j = b) :
      pairing d (axis i) (axis j) = (min a b : ℕ) := by
    have hij : i ≠ j := by rintro rfl; exact hne (hi.symm.trans hj)
    simp [pairing_axis, hij, hi, hj]
  rcases hx with ⟨ha, i, hi, hxi⟩ | ⟨i, j, _, hi, hj, rfl⟩ <;>
    rcases hy with ⟨hb, u, hu, hyu⟩ | ⟨u, v, _, hu, hv, rfl⟩
  · exact (hne (ha.trans hb.symm)).elim
  · rcases hxi with rfl | rfl <;>
      simp [pairing_neg_left, pairing_sub_right, mixed i u hi hu, mixed i v hi hv]
  · rcases hyu with rfl | rfl <;>
      simp [pairing_neg_right, pairing_sub_left, mixed i u hi hu, mixed j u hj hu]
  · simp [pairing_sub_left, pairing_sub_right, mixed i u hi hu, mixed i v hi hv,
      mixed j u hj hu, mixed j v hj hv]

/-- A basis of roots generating the integral span and having the type A Gram. -/
def GeneratesTypeA (d : ℕ → ℕ) (B : Set (Fin n → ℤ)) (r : ℕ) : Prop :=
  ∃ g : Fin r → (Fin n → ℤ), Set.range g ⊆ B ∧
    Submodule.span ℤ (Set.range g) = Submodule.span ℤ B ∧
    LinearIndependent ℤ g ∧
    ∀ i j, pairing d (g i) (g j) = (if i = j then 1 else 0) + 1

private theorem independent_by_coords (g : Fin r → (Fin n → ℤ)) (b : Fin r ↪ Fin n)
    (h : ∀ i j, g j (b i) = if i = j then 1 else 0) : LinearIndependent ℤ g := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have he := congrFun hc (b i)
  simpa [Finset.sum_apply, Pi.smul_apply, h, mul_ite] using he

/-- A degree-one block with r labels has type A of rank r. -/
theorem rootBlock_one (d : ℕ → ℕ) (b : Fin r ↪ Fin n)
    (hb : ∀ a : Fin n, d a = 1 ↔ ∃ i, b i = a) :
    GeneratesTypeA d (rootBlock (n := n) d 1) r := by
  let g := fun i => axis (b i)
  have he (i) := (hb _).mpr ⟨i, rfl⟩
  have hsub : Set.range g ⊆ rootBlock d 1 := by
    rintro _ ⟨i, rfl⟩
    exact Or.inl ⟨rfl, b i, he i, Or.inl rfl⟩
  refine ⟨g, hsub, le_antisymm (Submodule.span_mono hsub) ?_, ?_, ?_⟩
  · apply Submodule.span_le.mpr
    have hm (a : Fin n) (ha : d a = 1) :
        axis a ∈ Submodule.span ℤ (Set.range g) := by
      obtain ⟨i, rfl⟩ := (hb a).mp ha
      exact Submodule.subset_span ⟨i, rfl⟩
    rintro x (⟨_, a, ha, rfl | rfl⟩ | ⟨a, c, _, ha, hc, rfl⟩)
    · exact hm a ha
    · exact Submodule.neg_mem _ (hm a ha)
    · exact Submodule.sub_mem _ (hm a ha) (hm c hc)
  · apply independent_by_coords g b
    intro i j
    simp [g, axis, Pi.single_apply]
  · intro i j
    simp [g, pairing_axis, he]

/-- A block of degree at least two with one anchor and r other labels
has type A of rank r. In particular a singleton contributes no generators. -/
theorem rootBlock_high (d : ℕ → ℕ) (k : ℕ) (hk : 2 ≤ k)
    (p : Fin n) (b : Fin r ↪ Fin n) (hp : ∀ i, b i ≠ p)
    (hb : ∀ a : Fin n, d a = k ↔ a = p ∨ ∃ i, b i = a) :
    GeneratesTypeA d (rootBlock (n := n) d k) r := by
  let g := fun i => axis (b i) - axis p
  have he (i) := (hb _).mpr (Or.inr ⟨i, rfl⟩)
  have hdp := (hb p).mpr (Or.inl rfl)
  have hsub : Set.range g ⊆ rootBlock d k := by
    rintro _ ⟨i, rfl⟩
    exact Or.inr ⟨b i, p, hp i, he i, hdp, rfl⟩
  refine ⟨g, hsub, le_antisymm (Submodule.span_mono hsub) ?_, ?_, ?_⟩
  · apply Submodule.span_le.mpr
    have hm (a : Fin n) (ha : d a = k) :
        axis a - axis p ∈ Submodule.span ℤ (Set.range g) := by
      rcases (hb a).mp ha with rfl | ⟨i, rfl⟩
      · simp
      · exact Submodule.subset_span ⟨i, rfl⟩
    rintro x (⟨h, _⟩ | ⟨a, c, _, ha, hc, rfl⟩)
    · omega
    · change axis a - axis c ∈ Submodule.span ℤ (Set.range g)
      simpa only [sub_sub_sub_cancel_right] using
        Submodule.sub_mem _ (hm a ha) (hm c hc)
  · apply independent_by_coords g b
    intro i j
    simp [g, axis, Pi.single_apply, hp]
  · intro i j
    simp [g, pairing_sub_left, pairing_sub_right, pairing_axis, he, hdp, hp, (hp j).symm]

private theorem enumerate_block (s : Finset (Fin n)) :
    ∃ b : Fin s.card ↪ Fin n, ∀ a, a ∈ s ↔ ∃ i, b i = a := by
  let b := s.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))
  refine ⟨b, fun a => ⟨fun ha => ?_, ?_⟩⟩
  · exact ⟨s.equivFin ⟨a, ha⟩, congrArg Subtype.val (s.equivFin.symm_apply_apply ⟨a, ha⟩)⟩
  · rintro ⟨i, rfl⟩
    exact (s.equivFin.symm i).property

def degreeBlock (n : ℕ) (d : ℕ → ℕ) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => d i = k

theorem rootBlock_one_card (n : ℕ) (d : ℕ → ℕ) :
    GeneratesTypeA d (rootBlock (n := n) d 1) (degreeBlock n d 1).card := by
  obtain ⟨b, hb⟩ := enumerate_block (degreeBlock n d 1)
  apply rootBlock_one d b
  intro a
  rw [← hb]
  simp [degreeBlock]

theorem rootBlock_high_card (n : ℕ) (d : ℕ → ℕ) (k : ℕ) (hk : 2 ≤ k)
    (hs : (degreeBlock n d k).Nonempty) :
    GeneratesTypeA d (rootBlock (n := n) d k) ((degreeBlock n d k).card - 1) := by
  obtain ⟨p, hp⟩ := hs
  obtain ⟨b, hb⟩ := enumerate_block ((degreeBlock n d k).erase p)
  rw [← Finset.card_erase_of_mem hp]
  apply rootBlock_high d k hk p b
  · intro i
    exact (Finset.mem_erase.mp ((hb _).mpr ⟨i, rfl⟩)).1
  · intro a
    rw [← hb]
    by_cases h : a = p
    · simp [h, (Finset.mem_filter.mp hp).2]
    · simp [h, degreeBlock]

/-- Orthogonality extends from the generators to the entire integral spans. -/
theorem rootBlock_span_orthogonal {d : ℕ → ℕ} {a b : ℕ} {x y : Fin n → ℤ}
    (hne : a ≠ b) (hx : x ∈ Submodule.span ℤ (rootBlock d a))
    (hy : y ∈ Submodule.span ℤ (rootBlock d b)) :
    pairing d x y = 0 := by
  refine Submodule.span_induction₂ (p := fun u v _ _ => pairing d u v = 0)
    (fun _ _ hu hv => rootBlock_orthogonal hne hu hv) ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · intros; simp [pairing]
  · intros; simp [pairing]
  · intro u v w _ _ _ hu hv
    unfold pairing at *
    rw [add_dotProduct, hu, hv, add_zero]
  · intro u v w _ _ _ hv hw
    unfold pairing at *
    rw [mulVec_add, dotProduct_add, hv, hw, add_zero]
  · intro c u v _ _ hu
    unfold pairing at *
    rw [smul_dotProduct, hu, smul_zero]
  · intro c u v _ _ hv
    unfold pairing at *
    rw [mulVec_smul, dotProduct_smul, hv, smul_zero]

end WordLattice
