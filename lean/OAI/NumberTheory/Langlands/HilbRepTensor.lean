module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import OAI.NumberTheory.Langlands.HilbRepDefs

/-!
# Finite tensor products: core definitions

* `HilbTensor E`: completed Hilbert tensor product of a family of inner product spaces.
  Specified by the pure tensor map with product Gram kernel and dense span.
* `HilbRep.tensor π`: external tensor product of Hilbert representations,
  on that Hilbert space.

To keep the definitions total and lightweight, we choose data satisfying these
properties if possible. We prove them for **finite** index types, with locally
compact groups in the representation case, in subsequent files.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace OAI.NumberTheory.Langlands

section

variable {ι : Type} (E : ι → Type)
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]

namespace HilbTensor

/-- Candidate tensor product. -/
structure Model where
  V : Type
  [normed : NormedAddCommGroup V]
  [ips : InnerProductSpace ℂ V]
  [complete : CompleteSpace V]
  pure : ContinuousMultilinearMap ℂ E V

attribute [instance] Model.normed Model.ips Model.complete

variable {E} in
/-- Specification of the tensor product. -/
def Model.Good (T : Model E) : Prop :=
  Dense (Submodule.span ℂ (Set.range T.pure) : Set T.V) ∧
    ∀ [Fintype ι] (x y : ∀ i, E i),
      ⟪T.pure x, T.pure y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ

local instance : Nonempty (Model E) := ⟨{ V := ℂ, pure := 0 }⟩

@[no_expose] def chosen : Model E :=
  Classical.epsilon Model.Good

lemma chosen_good (h : ∃ T : Model E, T.Good) : (chosen E).Good :=
  Classical.epsilon_spec h

end HilbTensor

/-- Completed Hilbert tensor product (unspecified for infinite index type). -/
abbrev HilbTensor : Type := (HilbTensor.chosen E).V

namespace HilbTensor

/-- Pure tensors. -/
def pure : ContinuousMultilinearMap ℂ E (HilbTensor E) :=
  (chosen E).pure

variable {E} {F : ι → Type} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]

/-- Map induced on tensor products. -/
def map (T : ∀ i, E i →L[ℂ] F i) : HilbTensor E →L[ℂ] HilbTensor F :=
  Classical.epsilon fun S => ∀ x, S (pure E x) = pure F (fun i => T i (x i))

end HilbTensor

end

namespace HilbRep

variable {ι : Type} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  (π : ∀ i, HilbRep (G i))

local notation "E" => (fun i => V (π i))

structure TensorAction where
  ρ : (∀ i, G i) →* HilbTensor E →L[ℂ] HilbTensor E
  continuous_ρ (x) : Continuous fun g => ρ g x

variable {π} in
def TensorAction.Good (A : TensorAction π) : Prop :=
  ∀ g x, A.ρ g (HilbTensor.pure E x) = HilbTensor.pure E (fun i => (π i).ρ (g i) (x i))

local instance : Nonempty (TensorAction π) := ⟨1, fun _ => continuous_const⟩

@[no_expose] def tensorAction : TensorAction π :=
  Classical.epsilon TensorAction.Good

lemma tensorAction_good (h : ∃ A : TensorAction π, A.Good) : (tensorAction π).Good :=
  Classical.epsilon_spec h

/-- External tensor product, for finite families of locally compact groups.
See the file header regarding totalization. -/
abbrev tensor : HilbRep (∀ i, G i) where
  V := HilbTensor E
  ρ := (tensorAction π).ρ
  continuous_ρ := (tensorAction π).continuous_ρ

/-- Pure tensors in the external tensor product. -/
abbrev tensorPure : ContinuousMultilinearMap ℂ E (tensor π) :=
  HilbTensor.pure E

end HilbRep

end OAI.NumberTheory.Langlands
