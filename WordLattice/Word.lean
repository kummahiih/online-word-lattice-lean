import WordLattice.Basic
import Mathlib.Data.Fintype.Card

/-! The reference relation is defined solely by strict positions in a list.
All labels have decidable equality. The alphabet need not be finite. -/

namespace WordLattice

variable {α : Type*}

def Edge (w : List α) (a b : α) : Prop :=
  ∃ i j : ℕ, i < j ∧ w[i]? = some a ∧ w[j]? = some b

theorem Edge.mem {w : List α} {a b : α} (h : Edge w a b) : a ∈ w ∧ b ∈ w := by
  obtain ⟨i, j, _, hi, hj⟩ := h
  exact ⟨List.mem_iff_getElem?.mpr ⟨i, hi⟩, List.mem_iff_getElem?.mpr ⟨j, hj⟩⟩

theorem edge_append (w : List α) (c a b : α) :
    Edge (w ++ [c]) a b ↔ Edge w a b ∨ (a ∈ w ∧ b = c) := by
  constructor
  · rintro ⟨i, j, h, ha, hb⟩
    have hj := (List.getElem?_eq_some_iff.mp hb).choose
    simp only [List.length_append, List.length_singleton] at hj
    rw [List.getElem?_append_left (by omega)] at ha
    by_cases hj' : j < w.length
    · rw [List.getElem?_append_left hj'] at hb
      exact .inl ⟨i, j, h, ha, hb⟩
    · rw [List.getElem?_append_right (by omega), show j - w.length = 0 by omega] at hb
      exact .inr ⟨List.mem_iff_getElem?.mpr ⟨i, ha⟩, (Option.some.inj hb).symm⟩
  · rintro (⟨i, j, h, ha, hb⟩ | ⟨ha, rfl⟩)
    · have hj := (List.getElem?_eq_some_iff.mp hb).choose
      exact ⟨i, j, h, (List.getElem?_append_left (by omega)).trans ha,
        (List.getElem?_append_left hj).trans hb⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
      have hi' := (List.getElem?_eq_some_iff.mp hi).choose
      exact ⟨i, w.length, hi', (List.getElem?_append_left hi').trans hi, by simp⟩

variable [DecidableEq α]

def rank (w : List α) : ℕ := w.toFinset.card

/-- Count distinct letters before the first occurrence, or all letters if absent. -/
def index (w : List α) (a : α) : ℕ := (w.take (w.idxOf a)).toFinset.card

open scoped Classical in
noncomputable def height (w : List α) (b : α) : ℕ :=
  (w.toFinset.filter fun a => Edge w a b).card

theorem index_lt {w : List α} {a : α} (ha : a ∈ w) : index w a < rank w := by
  apply Finset.card_lt_card
  constructor
  · intro x hx
    exact List.mem_toFinset.mpr (List.take_subset _ _ (List.mem_toFinset.mp hx))
  · intro h
    have hx := List.mem_toFinset.mp (h (List.mem_toFinset.mpr ha))
    exact (lt_irrefl _) ((List.mem_take_iff_idxOf_lt ha).mp hx)

theorem index_strict {w : List α} {a b : α} (ha : a ∈ w)
    (hlt : w.idxOf a < w.idxOf b) : index w a < index w b := by
  apply Finset.card_lt_card
  constructor
  · intro x hx
    have hm := List.mem_toFinset.mp hx
    have hxw := List.take_subset _ _ hm
    exact List.mem_toFinset.mpr ((List.mem_take_iff_idxOf_lt hxw).mpr
      (lt_trans ((List.mem_take_iff_idxOf_lt hxw).mp hm) hlt))
  · intro h
    have hx := List.mem_toFinset.mp (h (List.mem_toFinset.mpr
      ((List.mem_take_iff_idxOf_lt ha).mpr hlt)))
    exact (lt_irrefl _) ((List.mem_take_iff_idxOf_lt ha).mp hx)

/-- The observed alphabet in first-occurrence order. -/
noncomputable def order (w : List α) : ↥w.toFinset ≃ Fin (rank w) :=
  Equiv.ofBijective (fun a => ⟨index w a, index_lt (List.mem_toFinset.mp a.property)⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by rw [Fintype.card_coe, Fintype.card_fin]; rfl⟩
    intro a b hab
    have h : index w a = index w b := congrArg Fin.val hab
    have ha := List.mem_toFinset.mp a.property
    have hb := List.mem_toFinset.mp b.property
    rcases lt_trichotomy (w.idxOf a.val) (w.idxOf b.val) with ht | ht | ht
    · exact False.elim ((index_strict ha ht).ne h)
    · have e := List.getElem?_idxOf ha
      rw [ht, List.getElem?_idxOf hb] at e
      exact Subtype.ext (Option.some.inj e).symm
    · exact False.elim ((index_strict hb ht).ne h.symm))

theorem rank_append (w : List α) (a : α) :
    rank (w ++ [a]) = if a ∈ w then rank w else rank w + 1 := by
  by_cases ha : a ∈ w
  · simp [rank, ha, Finset.insert_eq_of_mem (List.mem_toFinset.mpr ha)]
  · simp [rank, ha]

theorem index_append {w : List α} {a c : α} (ha : a ∈ w ++ [c]) :
    index (w ++ [c]) a = index w a := by
  unfold index
  by_cases ha' : a ∈ w
  · rw [List.idxOf_append_of_mem ha', List.take_append_of_le_length List.idxOf_le_length]
  · have h : a = c := by simpa [ha'] using ha
    subst c
    simp [List.idxOf_append_of_notMem ha', List.idxOf_eq_length_iff.mpr ha']

theorem height_le (w : List α) (b : α) : height w b ≤ rank w :=
  by classical exact Finset.card_filter_le _ _

theorem height_append (w : List α) (c b : α) :
    height (w ++ [c]) b = if b = c then rank w else height w b := by
  classical
  by_cases h : b = c
  · subst b
    rw [ite_eq_left rfl]
    unfold height rank
    congr 1
    ext a
    simp only [Finset.mem_filter, List.mem_toFinset, edge_append, and_true]
    exact ⟨fun ⟨_, hx⟩ => hx.elim (fun e => e.mem.1) id,
      fun hx => ⟨List.mem_append_left _ hx, Or.inr hx⟩⟩
  · rw [ite_eq_right h]
    unfold height
    congr 1
    ext a
    simp only [Finset.mem_filter, List.mem_toFinset, edge_append, h, and_false, or_false]
    exact ⟨fun ⟨_, e⟩ => ⟨e.mem.1, e⟩, fun ⟨ha, e⟩ => ⟨List.mem_append_left _ ha, e⟩⟩

theorem edge_iff (w : List α) (a b : α) :
    Edge w a b ↔ a ∈ w ∧ index w a < height w b := by
  induction w using List.reverseRecOn with
  | nil => simp [Edge]
  | append_singleton w c ih =>
    rw [edge_append, ih, height_append]
    by_cases ha : a ∈ w ++ [c]
    · rw [index_append ha]
      by_cases hw : a ∈ w
      · simp [ha, hw]
        split <;> simp_all [index_lt hw]
      · have he : index w a = rank w := by
          simp [index, List.idxOf_eq_length_iff.mpr hw, rank]
        simp only [hw, false_and, or_self, ha, true_and, he]
        have := height_le w b
        split <;> simp [not_lt_of_ge this]
    · have hw : a ∉ w := fun h => ha (List.mem_append_left _ h)
      simp [ha, hw]

end WordLattice
