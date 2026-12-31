module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Permission.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Divisor spaces

As in Paper 3, `def:markers`: one unary summand per leg and one graph summand per pair.
We encode compactly supported functions on an open permission by zero extension,
requiring `tsupport` contained in the permission.
-/

@[expose] public section

noncomputable section

open CompactlySupported

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

variable {Z : Type} [TopologicalSpace Z]

/-- Functions supported within `U`. -/
def CcOn (U : Set Z) : Submodule ℝ C_c(Z, ℝ) where
  carrier := {f | tsupport f ⊆ U}
  zero_mem' := by simp
  add_mem' {f g} hf hg := (tsupport_add _ _).trans (Set.union_subset hf hg)
  smul_mem' a f hf := (tsupport_smul_subset_right (fun _ => a) _).trans hf

lemma tsupport_op_subset (op : ℝ → ℝ → ℝ) (hop : op 0 0 = 0)
    (f g : C_c(Z, ℝ)) :
    tsupport (fun x => op (f x) (g x)) ⊆ tsupport f ∪ tsupport g := by
  unfold tsupport
  rw [← closure_union]
  apply closure_mono
  intro x hx
  contrapose! hx
  have ⟨h₁, h₂⟩ : f x = 0 ∧ g x = 0 := by simpa using hx
  simp [h₁, h₂, hop]

namespace CcOn

variable {U : Set Z}

lemma mem_iff {f : C_c(Z, ℝ)} : f ∈ CcOn U ↔ tsupport f ⊆ U := Iff.rfl

instance : Lattice (CcOn U) := fast_instance% Subtype.lattice
  (fun {f g} hf hg => (tsupport_op_subset (· ⊔ ·) (sup_idem _) f g).trans
    (Set.union_subset hf hg))
  (fun {f g} hf hg => (tsupport_op_subset (· ⊓ ·) (inf_idem _) f g).trans
    (Set.union_subset hf hg))

instance : IsOrderedAddMonoid (CcOn U) where
  add_le_add_left _ _ h _ x := add_le_add_left (h x) _

instance : IsOrderedModule ℝ (CcOn U) where
  smul_le_smul_of_nonneg_left _ ha _ _ h x := mul_le_mul_of_nonneg_left (h x) ha
  smul_le_smul_of_nonneg_right _ h _ _ ha x := mul_le_mul_of_nonneg_right ha (h x)

end CcOn

namespace Permission

variable (P : Permission Z) (Y : Type) [TopologicalSpace Y]

/-- Real divisor profiles on a permitted power. -/
abbrev Dvs : Type :=
  (Fin P.n → C_c(Y, ℝ)) × ((p : PairIdx P.n) → CcOn (P.perm p))

instance : IsOrderedModule ℝ (P.Dvs Y) where
  smul_le_smul_of_nonneg_left _ ha _ _ h :=
    ⟨fun i x => mul_le_mul_of_nonneg_left (h.1 i x) ha,
     fun p => smul_le_smul_of_nonneg_left (h.2 p) ha⟩
  smul_le_smul_of_nonneg_right _ h _ _ ha :=
    ⟨fun i x => mul_le_mul_of_nonneg_right ha (h.1 i x),
     fun p => smul_le_smul_of_nonneg_right ha (h.2 p)⟩

/-- Place a unary divisor on one leg. -/
def unary (i : Fin P.n) : C_c(Y, ℝ) →ₗ[ℝ] P.Dvs Y :=
  (LinearMap.inl _ _ _).comp (LinearMap.single ℝ (fun _ => C_c(Y, ℝ)) i)

/-- Place a graph divisor on a pair. -/
def graph (p : PairIdx P.n) : (CcOn (P.perm p)) →ₗ[ℝ] P.Dvs Y :=
  (LinearMap.inr _ _ _).comp (LinearMap.single ℝ (fun q => CcOn (P.perm q)) p)

@[simp]
lemma unary_fst (i : Fin P.n) (f) :
    (P.unary Y i f).1 = Pi.single i f := rfl

@[simp]
lemma unary_snd (i : Fin P.n) (f) :
    (P.unary Y i f).2 = 0 := rfl

@[simp]
lemma graph_fst (p : PairIdx P.n) (f) :
    (P.graph Y p f).1 = 0 := rfl

@[simp]
lemma graph_snd (p : PairIdx P.n) (f) :
    (P.graph Y p f).2 = Pi.single p f := rfl

variable {P Y}

lemma sum_unary_graph (f : P.Dvs Y) :
    (∑ i, P.unary Y i (f.1 i)) + (∑ p, P.graph Y p (f.2 p)) = f := by
  apply Prod.ext
  · funext i
    simp [Prod.fst_sum, Finset.sum_apply, Finset.sum_pi_single]
  · funext p
    simp [Prod.snd_sum, Finset.sum_apply, Finset.sum_pi_single]

end Permission

end OAI.NumberTheory.Langlands.HeckeLFunctions
