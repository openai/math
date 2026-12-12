module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Module.Basic

/-! # Contraction to a point keeping the point fixed -/
@[expose] public section

open Set
open scoped unitInterval

namespace OAI.NumberTheory.Transcendence.Betti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y}

/-- There is a contraction keeping the point fixed. -/
def Collapses (x : X) : Prop :=
  (ContinuousMap.id X).HomotopicRel (.const X x) {x}

namespace Collapses

lemma contractibleSpace (hx : Collapses x) : ContractibleSpace X :=
  (contractible_iff_id_nullhomotopic X).mpr
    ⟨x, ContinuousMap.HomotopicRel.homotopic hx⟩

lemma iff_exists : Collapses x ↔ ∃ f : I × X → X, Continuous f ∧
    (∀ z, f (0, z) = z) ∧ (∀ z, f (1, z) = x) ∧ (∀ t, f (t, x) = x) := by
  constructor
  · rintro ⟨F⟩
    exact ⟨F, F.continuous, fun _ ↦ by simp, fun _ ↦ by simp, fun t ↦ F.eq_fst t rfl⟩
  · rintro ⟨f, cf, h₀, h₁, h⟩
    exact ⟨⟨⟨⟨f, cf⟩, h₀, h₁⟩, by
      rintro t z (rfl : z = x)
      exact h t⟩⟩

lemma prod (hx : Collapses x) (hy : Collapses y) : Collapses (x, y) := by
  rw [iff_exists] at *
  obtain ⟨f, cf, f₀, f₁, hf⟩ := hx
  obtain ⟨g, cg, g₀, g₁, hg⟩ := hy
  exact ⟨fun p ↦ (f (p.1, p.2.1), g (p.1, p.2.2)), by fun_prop,
    fun z ↦ Prod.ext (f₀ _) (g₀ _), fun z ↦ Prod.ext (f₁ _) (g₁ _),
    fun t ↦ Prod.ext (hf t) (hg t)⟩

lemma of_retract (i : C(X, Y)) (r : C(Y, X)) (h : ∀ z, r (i z) = z)
    (hx : Collapses (i x)) : Collapses x := by
  obtain ⟨f, cf, f₀, f₁, hf⟩ := iff_exists.mp hx
  refine iff_exists.mpr ⟨fun p ↦ r (f (p.1, i p.2)), by fun_prop, ?_, ?_, ?_⟩
  · intro z; simp only [f₀, h]
  · intro z; simp only [f₁, h]
  · intro t; simp only [hf, h]

lemma of_homeo (e : X ≃ₜ Y) (hx : Collapses (e x)) : Collapses x :=
  of_retract ⟨_, e.continuous⟩ ⟨_, e.symm.continuous⟩ e.symm_apply_apply hx

lemma convex [AddCommGroup X] [Module ℝ X] [ContinuousSMul ℝ X] [ContinuousAdd X]
    {s : Set X} (hs : Convex ℝ s) (x : s) : Collapses x := by
  refine iff_exists.mpr ⟨fun p ↦ ⟨(1 - p.1.val) • p.2.val + p.1.val • x.val,
    hs p.2.property x.property (sub_nonneg.mpr p.1.property.2) p.1.property.1
      (sub_add_cancel _ _)⟩,
    by fun_prop, ?_, ?_, ?_⟩
  · intro z; ext; simp
  · intro z; ext; simp
  · intro t; ext; simp [← add_smul]

lemma interval (t : I) : Collapses t :=
  convex (convex_Icc _ _) t

end Collapses
end OAI.NumberTheory.Transcendence.Betti
