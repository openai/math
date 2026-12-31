module

public import OAI.NumberTheory.Langlands.UFrame.Branch
public import OAI.NumberTheory.Langlands.UFrame.Epoch
public import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Loose frame decomposition

For passing open limit conditions to epochs, possibly followed by further branching.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.UFrame

variable {I J L : Type} {U : UFrame I} {V : UFrame J} {R : UFrame L}

/-- Loose frame decomposition. -/
def Cascade (R : UFrame L) (U : UFrame I) (W : L → UFrame I) : Prop :=
  ∀ ⦃P : I → Prop⦄, (∀ᶠ i in U.f, P i) → ∀ᶠ j in R.f, ∀ᶠ i in (W j).f, P i

lemma Cascade.refl (U : UFrame I) : U.Cascade U (fun _ => U) :=
  fun _ h => .of_forall fun _ => h

lemma Epoch.cascade (E : U.Epoch) : U.Cascade U E.inn :=
  fun _ h => E.eventually_iff.mp h

lemma Branch.cascade (b : U.Branch V) : U.Cascade V b.over :=
  fun _ h => b.eventually_iff.mp h

variable {W : L → UFrame I}

lemma Cascade.after (c : R.Cascade U W) (b : U.Branch V) :
    R.Cascade V (fun i => b.after (W i)) :=
  fun _ h => c (b.cascade h)

/-- Branch from another starting frame. -/
@[instance_reducible] def Branch.restage (b : U.Branch V) (D : UFrame I) :
    D.Branch (b.after D) :=
  ⟨b.base, b.over, b.back, .rfl⟩

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    {f : I → X} {x : X} {P : X → Prop}

lemma Cascade.open_limit (c : R.Cascade U W) (h : Tendsto f U.f (𝓝 x))
    (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ i in R.f, ∃ y, Tendsto f (W i).f (𝓝 y) ∧ P y := by
  obtain ⟨s, hxs, hsub, hc⟩ := LocallyCompactSpace.local_compact_nhds x _ hp
  filter_upwards [c (h hxs)] with i hi
  obtain ⟨y, hy, hy'⟩ := hc.ultrafilter_le_nhds ((W i).ultra.map f) (le_principal_iff.mpr hi)
  exact ⟨y, hy', hsub hy⟩

lemma Cascade.limit (c : R.Cascade U W) (h : ∃ x, Tendsto f U.f (𝓝 x)) :
    ∀ᶠ i in R.f, ∃ y, Tendsto f (W i).f (𝓝 y) := by
  obtain ⟨_, h⟩ := h
  filter_upwards [c.open_limit h (P := fun _ => True) (by simp)]
  rintro _ ⟨y, hy, _⟩
  exact ⟨y, hy⟩

end OAI.NumberTheory.Langlands.UFrame
