module

public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Largest invariant set of bits
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle

lemma bits {X : Type} [TopologicalSpace X] {ι : Type} [Finite ι]
    {f : X → ι} (hc : IsLocallyConstant f) (J : Type) [SMul J X] :
    ∃ (κ : Type) (_ : Finite κ) (g : κ → X → Bool),
      (∀ k, Continuous (g k) ∧ ∀ (j : J) x, g k (j • x) = g k x) ∧
      ∀ {α : Type} (h : X → α),
        (∀ (j : J) x, h (j • x) = h x) →
        (∀ ⦃x y⦄, f x = f y → h x = h y) →
        ∀ ⦃x y⦄, (∀ k, g k x = g k y) → h x = h y := by
  classical
  let κ := {q : ι → Bool // ∀ (j : J) x, q (f (j • x)) = q (f x)}
  refine ⟨κ, inferInstance, fun k => k.val ∘ f, fun k => ⟨(hc.comp _).continuous, k.2⟩, ?_⟩
  intro α h hi he x y e
  let q (i : ι) := decide (∃ z, f z = i ∧ h z = h y)
  have spec z : q (f z) = decide (h z = h y) := by
    simp only [q, decide_eq_decide]
    constructor
    · rintro ⟨w, e', d⟩
      rw [← he e', d]
    · exact fun d => ⟨z, rfl, d⟩
  have w : q (f x) = q (f y) :=
    e ⟨q, fun j z => by rw [spec, spec, hi]⟩
  simpa [spec] using w

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle
