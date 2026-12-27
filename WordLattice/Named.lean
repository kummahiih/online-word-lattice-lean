import WordLattice.Word

/-!
Named reconstruction (Theorem 3) and the restricted, balanced optional-factor
model (Section 7). The alphabet need not be finite. All sums use observed
support and the named matrices extend to the identity on absent labels.
-/

namespace WordLattice

variable {α : Type*} [DecidableEq α]

/-- The state with coincident ordinary interfaces and shared pass-through flag set. -/
@[ext]
structure OptionalState (α : Type*) where
  labels : Finset α
  edges : Finset (α × α)
  valid : edges ⊆ labels ×ˢ labels

namespace OptionalState

/-- Concatenation adds every ordered cross-pair and keeps all previous edges. -/
def join (s t : OptionalState α) : OptionalState α where
  labels := s.labels ∪ t.labels
  edges := s.edges ∪ t.edges ∪ (s.labels ×ˢ t.labels)
  valid := by
    rintro ⟨a,b⟩ h
    simp only [Finset.mem_union, Finset.mem_product] at h ⊢
    rcases h with (h|h)|h
    · obtain ⟨ha,hb⟩ := Finset.mem_product.mp (s.valid h)
      exact ⟨.inl ha, .inl hb⟩
    · obtain ⟨ha,hb⟩ := Finset.mem_product.mp (t.valid h)
      exact ⟨.inr ha, .inr hb⟩
    · exact ⟨.inl h.1, .inr h.2⟩

def empty : OptionalState α := ⟨∅, ∅, by simp⟩

def factor (a : α) : OptionalState α := ⟨{a}, ∅, by simp⟩

theorem join_assoc (s t u : OptionalState α) : join (join s t) u = join s (join t u) := by
  apply OptionalState.ext
  · simp [join, Finset.union_assoc]
  · simp only [join, Finset.union_product, Finset.product_union]
    ac_rfl

theorem empty_join (s : OptionalState α) : join empty s = s := by
  apply OptionalState.ext <;> simp [join, empty]

theorem join_empty (s : OptionalState α) : join s empty = s := by
  apply OptionalState.ext <;> simp [join, empty]

instance : Monoid (OptionalState α) where
  one := empty
  mul := join
  one_mul := empty_join
  mul_one := join_empty
  mul_assoc := join_assoc

/-- A product of optional singleton factors, with the balanced empty state as unit. -/
def eval (w : List α) : OptionalState α := (w.map factor).prod

theorem eval_append (u v : List α) : eval (u ++ v) = eval u * eval v := by
  simp [eval]

theorem eval_snoc (w : List α) (a : α) : eval (w ++ [a]) = join (eval w) (factor a) := by
  rw [eval_append]
  change eval w * eval [a] = eval w * factor a
  simp [eval]

theorem labels_eval (w : List α) : (eval w).labels = w.toFinset := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih => simp [eval_snoc, join, factor, ih]

theorem edges_eval (w : List α) (a b : α) :
    (a,b) ∈ (eval w).edges ↔ Edge w a b := by
  induction w using List.reverseRecOn with
  | nil =>
    change (a,b) ∈ (∅ : Finset (α × α)) ↔ Edge [] a b
    simp [Edge]
  | append_singleton w c ih =>
    simp [eval_snoc, join, labels_eval, factor, ih, edge_append, eq_comm (a := c)]

theorem edge_concat (u v : List α) (a b : α) :
    Edge (u ++ v) a b ↔ Edge u a b ∨ Edge v a b ∨ (a ∈ u ∧ b ∈ v) := by
  rw [← edges_eval, eval_append]
  change (a,b) ∈ (join (eval u) (eval v)).edges ↔ _
  simp [join, labels_eval, edges_eval]

end OptionalState

/-- Simon equivalence through length two. The empty subsequence is automatic. -/
def SimonTwo (u v : List α) : Prop :=
  u.toFinset = v.toFinset ∧ ∀ a b, Edge u a b ↔ Edge v a b

theorem simon_iff_optional (u v : List α) :
    SimonTwo u v ↔ OptionalState.eval u = OptionalState.eval v := by
  rw [OptionalState.ext_iff, OptionalState.labels_eval, OptionalState.labels_eval]
  apply and_congr_right
  intro _
  constructor
  · intro h
    ext ⟨a,b⟩
    rw [OptionalState.edges_eval, OptionalState.edges_eval, h]
  · intro h a b
    rw [← OptionalState.edges_eval, ← OptionalState.edges_eval, h]

/-- Strictly ordered positions agree with the usual subsequence predicate. -/
theorem edge_sublist (w : List α) (a b : α) : Edge w a b ↔ List.Sublist [a,b] w := by
  induction w with
  | nil => simp [Edge]
  | cons c w ih =>
    have hn : ¬ Edge [c] a b := by
      simpa [Edge] using (edge_append ([] : List α) c a b)
    change Edge ([c] ++ w) a b ↔ _
    rw [OptionalState.edge_concat, ih, List.mem_singleton, or_iff_right hn]
    constructor
    · rintro (h|⟨rfl,h⟩)
      · exact h.cons _
      · exact (List.singleton_sublist.mpr h).cons_cons _
    · intro h
      cases h with
      | cons _ e => exact .inl e
      | cons_cons _ e => exact .inr ⟨rfl,List.singleton_sublist.mp e⟩

/-- Agreement on every scattered subword of length at most two. -/
theorem simon_iff_sublists (u v : List α) :
    SimonTwo u v ↔ ∀ t : List α, t.length ≤ 2 → (t.Sublist u ↔ t.Sublist v) := by
  constructor
  · intro h t ht
    match t with
    | [] => simp
    | [a] => simp only [List.singleton_sublist]; rw [← List.mem_toFinset, h.1, List.mem_toFinset]
    | [a,b] => rw [← edge_sublist, ← edge_sublist, h.2]
    | _::_::_::_ => simp at ht
  · intro h
    constructor
    · ext a
      simpa using h [a] (by simp)
    · intro a b
      rw [edge_sublist, edge_sublist]
      exact h [a,b] (by simp)

open scoped Classical

noncomputable def rowSet (w : List α) (a : α) : Finset α :=
  w.toFinset.filter (Edge w a)

noncomputable def columnSet (w : List α) (b : α) : Finset α :=
  w.toFinset.filter (fun a => Edge w a b)

theorem mem_rowSet (w : List α) (a b : α) :
    b ∈ rowSet w a ↔ Edge w a b := by
  simp only [rowSet, Finset.mem_filter, List.mem_toFinset]
  exact ⟨And.right, fun e => ⟨e.mem.2, e⟩⟩

theorem mem_columnSet (w : List α) (a b : α) :
    a ∈ columnSet w b ↔ Edge w a b := by
  simp only [columnSet, Finset.mem_filter, List.mem_toFinset]
  exact ⟨And.right, fun e => ⟨e.mem.1, e⟩⟩

/-- Nested rows in first-occurrence order. -/
theorem rowSet_nested {w : List α} {a b : α} (ha : a ∈ w) (h : index w a ≤ index w b) :
    rowSet w b ⊆ rowSet w a := by
  intro x hx
  exact (mem_rowSet ..).mpr ((edge_iff ..).mpr
    ⟨ha, lt_of_le_of_lt h ((edge_iff ..).mp ((mem_rowSet ..).mp hx)).2⟩)

/-- Degree comparisons suffice for inclusion. -/
theorem rowSet_of_degree {w : List α} {a b : α} (ha : a ∈ w) (hb : b ∈ w)
    (h : (rowSet w b).card ≤ (rowSet w a).card) : rowSet w b ⊆ rowSet w a := by
  rcases le_total (index w a) (index w b) with h'|h'
  · exact rowSet_nested ha h'
  · exact (Finset.eq_of_subset_of_card_le (rowSet_nested hb h') h).symm.subset

theorem rowSet_tie {w : List α} {a b : α} (ha : a ∈ w) (hb : b ∈ w)
    (h : (rowSet w b).card = (rowSet w a).card) : rowSet w b = rowSet w a :=
  Finset.eq_of_subset_of_card_le (rowSet_of_degree ha hb h.le) h.ge

/-- The size of the upper level set includes the entire tie block of a. -/
noncomputable def throughTie (w : List α) (a : α) : Finset α :=
  w.toFinset.filter fun x => (rowSet w a).card ≤ (rowSet w x).card

/-- Reconstruct each entry from support and the named out- and indegrees.
No choice of an ordering within a tie is needed. -/
theorem reconstruct (w : List α) (a b : α) :
    Edge w a b ↔ a ∈ w ∧ (throughTie w a).card ≤ height w b := by
  change Edge w a b ↔ a ∈ w ∧ (throughTie w a).card ≤ (columnSet w b).card
  constructor
  · intro h
    refine ⟨h.mem.1, Finset.card_le_card ?_⟩
    intro x hx
    obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hx
    have hs := rowSet_of_degree (List.mem_toFinset.mp hm) h.mem.1 hd
    exact (mem_columnSet ..).mpr ((mem_rowSet ..).mp (hs ((mem_rowSet ..).mpr h)))
  · rintro ⟨ha,hc⟩
    by_contra hn
    have hlt : columnSet w b ⊂ throughTie w a := by
      constructor
      · intro x hx
        have he := (mem_columnSet ..).mp hx
        refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he.mem.1, ?_⟩
        by_contra! h
        exact hn ((mem_rowSet ..).mp
          (rowSet_of_degree ha he.mem.1 h.le ((mem_rowSet ..).mpr he)))
      · intro hs
        exact hn ((mem_columnSet ..).mp (hs (Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr ha, le_rfl⟩)))
    exact (Finset.card_lt_card hlt).not_ge hc

/-- Outgoing and incoming dictionaries on their actual common domain. -/
def SameDictionary (u v : List α) : Prop :=
  u.toFinset = v.toFinset ∧ ∀ a ∈ u.toFinset,
    (rowSet u a).card = (rowSet v a).card ∧ height u a = height v a

/-- Binary incidence on an arbitrary ambient alphabet. -/
noncomputable def namedEntry (w : List α) (a b : α) : ℤ := if Edge w a b then 1 else 0

/-- I + MMᵀ, indexed by names. -/
noncomputable def namedOut (w : List α) (a b : α) : ℤ :=
  (if a = b then 1 else 0) + ∑ x ∈ w.toFinset, namedEntry w a x * namedEntry w b x

/-- I + MᵀM, indexed by names. -/
noncomputable def namedIn (w : List α) (a b : α) : ℤ :=
  (if a = b then 1 else 0) + ∑ x ∈ w.toFinset, namedEntry w x a * namedEntry w x b

def SameGrams (u v : List α) : Prop :=
  u.toFinset = v.toFinset ∧ namedOut u = namedOut v ∧ namedIn u = namedIn v

omit [DecidableEq α] in
private theorem entry_square (w : List α) (a b : α) :
    namedEntry w a b * namedEntry w a b = namedEntry w a b := by
  unfold namedEntry
  split <;> simp

theorem namedOut_self (w : List α) (a : α) :
    namedOut w a a = 1 + ((rowSet w a).card : ℤ) := by
  simp only [namedOut, entry_square]
  simp [namedEntry, rowSet]

theorem namedIn_self (w : List α) (a : α) :
    namedIn w a a = 1 + (height w a : ℤ) := by
  simp only [namedIn, entry_square]
  simp [namedEntry, height]

theorem named_absent {w : List α} {a : α} (ha : a ∉ w) (b : α) :
    namedOut w a b = (if a = b then 1 else 0) ∧
    namedIn w a b = (if a = b then 1 else 0) := by
  have hn (x : α) : ¬Edge w a x := fun he => ha he.mem.1
  have hm (x : α) : ¬Edge w x a := fun he => ha he.mem.2
  simp [namedOut, namedIn, namedEntry, hn, hm]

theorem SimonTwo.grams {u v : List α} (h : SimonTwo u v) : SameGrams u v := by
  have e : namedEntry u = namedEntry v := by
    funext a b
    simp [namedEntry, h.2]
  refine ⟨h.1, ?_, ?_⟩ <;> funext a b <;> simp [namedIn, namedOut, h.1, e]

theorem SameGrams.dictionary {u v : List α} (h : SameGrams u v) : SameDictionary u v := by
  refine ⟨h.1, fun a _ => ?_⟩
  have ho : namedOut u a a = namedOut v a a := by rw [h.2.1]
  have hi : namedIn u a a = namedIn v a a := by rw [h.2.2]
  simp only [namedOut_self, namedIn_self] at ho hi
  omega

theorem SameDictionary.simon {u v : List α} (h : SameDictionary u v) : SimonTwo u v := by
  refine ⟨h.1, fun a b => ?_⟩
  have mem (x : α) : x ∈ u ↔ x ∈ v := by rw [← List.mem_toFinset, h.1, List.mem_toFinset]
  by_cases ha : a ∈ u
  · by_cases hb : b ∈ u
    · have eq : throughTie u a = throughTie v a := by
        unfold throughTie
        rw [← h.1]
        apply Finset.filter_congr
        intro x hx
        rw [(h.2 a (List.mem_toFinset.mpr ha)).1, (h.2 x hx).1]
      rw [reconstruct u, reconstruct v, eq, (h.2 b (List.mem_toFinset.mpr hb)).2, mem]
    · exact ⟨fun e => False.elim (hb e.mem.2), fun e => False.elim (hb ((mem b).mpr e.mem.2))⟩
  · exact ⟨fun e => False.elim (ha e.mem.1), fun e => False.elim (ha ((mem a).mpr e.mem.1))⟩

/-- Theorem 3, with both Grams extended to the full named frame. -/
theorem simon_iff_grams (u v : List α) : SimonTwo u v ↔ SameGrams u v :=
  ⟨SimonTwo.grams, fun h => h.dictionary.simon⟩

/-- Theorem 3, stated using the two degree dictionaries on observed support. -/
theorem simon_iff_dictionary (u v : List α) : SimonTwo u v ↔ SameDictionary u v :=
  ⟨fun h => h.grams.dictionary, SameDictionary.simon⟩

section Counterexamples

-- Evaluate the small examples by the proved optional-state interpretation.
private def bit (w : List Bool) (a b : Bool) : ℤ :=
  if (a,b) ∈ (OptionalState.eval w).edges then 1 else 0

private theorem named_bit (w : List Bool) (a b : Bool) : namedEntry w a b = bit w a b := by
  simp [namedEntry, bit, OptionalState.edges_eval]

private theorem diff_edges {u v : List Bool}
    (h : (OptionalState.eval u).edges ≠ (OptionalState.eval v).edges) : ¬ SimonTwo u v :=
  fun hs => h (congrArg OptionalState.edges ((simon_iff_optional u v).mp hs))

/-- abb and baa, with a = false and b = true. -/
theorem outgoing_collision :
    let u := [false,true,true]
    let v := [true,false,false]
    u.toFinset = v.toFinset ∧ namedOut u = namedOut v ∧ namedIn u ≠ namedIn v ∧ ¬ SimonTwo u v := by
  dsimp only
  refine ⟨by decide, ?_, ?_, diff_edges (by decide)⟩
  · funext a b
    simp only [namedOut, named_bit]
    cases a <;> cases b <;> decide
  · intro h
    have e := congrFun (congrFun h false) false
    simp only [namedIn, named_bit] at e
    exact (by decide : ¬_ ) e

/-- The reversed collision shows that the outgoing data are also necessary. -/
theorem incoming_collision :
    let u := [true,true,false]
    let v := [false,false,true]
    u.toFinset = v.toFinset ∧ namedIn u = namedIn v ∧ namedOut u ≠ namedOut v ∧ ¬ SimonTwo u v := by
  dsimp only
  refine ⟨by decide, ?_, ?_, diff_edges (by decide)⟩
  · funext a b
    simp only [namedIn, named_bit]
    cases a <;> cases b <;> decide
  · intro h
    have e := congrFun (congrFun h false) false
    simp only [namedOut, named_bit] at e
    exact (by decide : ¬_ ) e

/-- An isolated observed label and an absent label have identical paired Grams. -/
theorem support_collision :
    namedOut [false] = namedOut [] ∧ namedIn [false] = namedIn [] ∧ ¬ SimonTwo [false] [] := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · funext a b
    simp only [namedOut, named_bit]
    cases a <;> cases b <;> decide
  · funext a b
    simp only [namedIn, named_bit]
    cases a <;> cases b <;> decide
  · have := h.1
    simp at this

/-- Swapping a and b preserves the paired Grams up to simultaneous relabeling,
while the named relations for ab and ba are distinct. -/
theorem name_collision :
    let u := [false,true]
    let v := [true,false]
    u.toFinset = v.toFinset ∧
    (∀ a b, namedOut u a b = namedOut v (!a) (!b) ∧ namedIn u a b = namedIn v (!a) (!b)) ∧
      ¬ SimonTwo u v := by
  dsimp only
  refine ⟨by decide, ?_, diff_edges (by decide)⟩
  intro a b
  simp only [namedIn, namedOut, named_bit]
  cases a <;> cases b <;> decide

/-- Equality through length two does not control length three.
Here `Sublist` allows gaps between matching positions. -/
theorem level_three_collision :
    let u := [false,true,false,true]
    let v := [true,false,true,false]
    SimonTwo u v ∧ List.Sublist [false,false,true] u ∧ ¬ List.Sublist [false,false,true] v := by
  dsimp only
  refine ⟨?_, by decide, by decide⟩
  rw [simon_iff_optional, OptionalState.ext_iff]
  decide

end Counterexamples
end WordLattice
