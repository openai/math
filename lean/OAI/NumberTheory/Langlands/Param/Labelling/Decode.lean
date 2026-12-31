module

public import OAI.NumberTheory.Langlands.Param.FactorMap

/-!
# Decompositions via a labelling of the simple representations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {G : Type*} [Group G] [TopologicalSpace G] {ι : Type*}

/-- A labelling of simple parameters. -/
structure Labelling (f : ι → Param G) (valid : ι → Prop) : Prop where
  simple : ∀ {i}, valid i → (f i).Simple
  inj : ∀ {i j}, valid i → valid j → f i = f j → i = j
  surj : ∀ {P : Param G}, P.Simple → ∃ i, valid i ∧ f i = P

namespace Labelling

variable {f : ι → Param G} {valid : ι → Prop} (l : Labelling f valid)
  {s : Multiset ι} (P Q : Param G)

include l

@[elab_as_elim]
theorem induction {motive : Param G → Prop} (P : Param G)
    (zero : motive 0) (block : ∀ i, valid i → motive (f i))
    (add : ∀ A B : Param G, motive A → motive B → motive (A + B)) : motive P := by
  refine simple_induction P zero ?_ add
  intro A h
  obtain ⟨i, hi, rfl⟩ := l.surj h
  exact block i hi

theorem decode_spec :
    (∀ i ∈ P.decode f valid, valid i) ∧ ((P.decode f valid).map f).sum = P := by
  apply decode_spec_of_exists
  induction P using l.induction with
  | zero => exact ⟨0, by simp⟩
  | block i hi => exact ⟨{i}, by simp [hi]⟩
  | add A B hA hB =>
    obtain ⟨s, hs, rfl⟩ := hA
    obtain ⟨t, ht, rfl⟩ := hB
    exact ⟨s + t, fun i h => (Multiset.mem_add.mp h).elim (hs i) (ht i), by simp⟩

theorem valid_decode {P : Param G} {i : ι} (h : i ∈ P.decode f valid) : valid i :=
  (l.decode_spec P).1 i h

theorem sum_decode : ((P.decode f valid).map f).sum = P :=
  (l.decode_spec P).2

theorem map_eq_factors (hv : ∀ i ∈ s, valid i) (he : (s.map f).sum = P) :
    s.map f = P.factors := by
  refine (factors_eq P ?_ he).symm
  intro A h
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp h
  exact l.simple (hv i hi)

theorem map_decode : (P.decode f valid).map f = P.factors :=
  l.map_eq_factors P (l.decode_spec P).1 (l.sum_decode P)

theorem decode_eq (hv : ∀ i ∈ s, valid i) (he : (s.map f).sum = P) :
    P.decode f valid = s :=
  multiset_map_inj (fun _ hx _ hy => l.inj (l.valid_decode hx) (hv _ hy))
    ((l.map_decode P).trans (l.map_eq_factors P hv he).symm)

theorem decode_zero : (0 : Param G).decode f valid = 0 :=
  l.decode_eq 0 (by simp) (by simp)

theorem decode_add : (P + Q).decode f valid = P.decode f valid + Q.decode f valid :=
  l.decode_eq _ (fun _ h => (Multiset.mem_add.mp h).elim l.valid_decode l.valid_decode)
    (by simp [l.sum_decode])

theorem decode_block {i : ι} (hi : valid i) : (f i).decode f valid = {i} :=
  l.decode_eq _ (by simp [hi]) (by simp)

theorem decode_injective : Function.Injective (fun A : Param G => A.decode f valid) := by
  intro A B h
  change A.decode _ _ = _ at h
  rw [← l.sum_decode A, h, l.sum_decode]

theorem decode_le_iff : P.decode f valid ≤ Q.decode f valid ↔ P ≤ Q := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := exists_add_of_le h
    rw [← l.sum_decode Q, hs, Multiset.map_add, Multiset.sum_add, l.sum_decode]
    exact le_self_add
  · rintro ⟨R, rfl⟩
    rw [l.decode_add]
    exact le_self_add

theorem mem_decode {i : ι} : i ∈ P.decode f valid ↔ valid i ∧ f i ≤ P := by
  constructor
  · intro h
    refine ⟨l.valid_decode h, le_of_mem_factors ?_⟩
    rw [← l.map_decode]
    exact Multiset.mem_map.mpr ⟨i, h, rfl⟩
  · rintro ⟨hi, h⟩
    rwa [← l.decode_le_iff, l.decode_block hi, Multiset.singleton_le] at h

theorem count_decode [DecidableEq ι] {i : ι} (hi : valid i) :
    (P.decode f valid).count i = (f i).mult P := by
  classical
  induction P using l.induction with
  | zero => simp [l.decode_zero]
  | add _ _ h₁ h₂ => simp [l.decode_add, h₁, h₂]
  | block j hj =>
    rw [l.decode_block hj, (l.simple hj).mult]
    have : f i = f j ↔ i = j := ⟨l.inj hi hj, congr_arg f⟩
    simp [Multiset.count_singleton, this]

end Labelling
end OAI.NumberTheory.Langlands.Param
