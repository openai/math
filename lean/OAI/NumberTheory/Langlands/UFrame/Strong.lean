module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
import Mathlib.Data.Finset.Preimage

/-!
# Strong ultrafilters

For use in nonstandard arguments needing many simultaneous choices, even with adaptive
dependence of new parameter families on previous choices. Existence via the good-ultrafilter
construction in `StrongExist`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open Filter

variable {I : Type*} {U : UFrame I} {K : Type*}

/-- Arbitrary slow diagonalization at size `K`. -/
def Strong (U : UFrame I) (K : Type*) : Prop :=
  ∀ P : I → Finset K → Prop, (∀ s, ∀ᶠ i in U.f, P i s) →
    ∃ g : I → Finset K, (∀ᶠ i in U.f, P i (g i)) ∧ ∀ k, ∀ᶠ i in U.f, k ∈ g i

theorem Strong.saturation (hu : U.Strong K) {X : I → Type*} [∀ i, Nonempty (X i)]
    {P : ∀ i, K → X i → Prop} (h : ∀ s : Finset K, ∀ᶠ i in U.f, ∃ x, ∀ k ∈ s, P i k x) :
    ∃ x : ∀ i, X i, ∀ k, ∀ᶠ i in U.f, P i k (x i) := by
  obtain ⟨g, hg, hk⟩ := hu _ h
  obtain ⟨x, hx⟩ := U.eventually_exists.mp hg
  exact ⟨x, fun k => (hx.and (hk k)).mono fun _ ⟨a, b⟩ => a k b⟩

theorem Strong.mono (hu : U.Strong K) {J : Type*} (e : J ↪ K) : U.Strong J := by
  intro P h
  let r (s : Finset K) := s.preimage e e.injective.injOn
  obtain ⟨g, hg, hk⟩ := hu (fun i s => P i (r s)) (fun s => h (r s))
  exact ⟨_, hg, fun j => (hk (e j)).mono fun _ => Finset.mem_preimage.mpr⟩

theorem Strong.ci [Infinite K] (hu : U.Strong K) : U.CI := by
  have ⟨g, _, hk⟩ := hu.mono (Infinite.natEmbedding K) (fun _ _ => True)
    (fun _ => eventually_true _)
  refine ⟨fun i => (g i).sup id, tendsto_atTop.mpr fun n => ?_⟩
  exact (hk n).mono fun _ hn => Finset.le_sup (f := id) hn

end OAI.NumberTheory.Langlands.UFrame
