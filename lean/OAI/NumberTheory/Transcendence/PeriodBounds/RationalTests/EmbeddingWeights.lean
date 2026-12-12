module

public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.EmbeddingData
public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.Envelope
import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-!
## Embedding weights and products

Portions are for the embeddings (coherent), PF by rational columns.
Here give equivalent data by place (`Tray`), over totally imaginary
number fields; choose either orientation per archimedean place.
In particular PF including convergence is equivalent.

See Weight for credits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice ExactCosts HeightBound Arith
open NumberField Filter MeasureTheory
open scoped Classical Matrix ComplexConjugate BigOperators
attribute [local instance] Arith.primes_fact

section
variable {K : Type} [Field K] [NumberField K]
variable {B : ConicProfile K} {t : ℝ}

lemma nv_eq (u : FinPlace K) (p : Nat.Primes) (σ : K →+* ℂ_[p.val])
    (h : ∀ k, u.abv k = ‖σ k‖) :
    nv u = coldNorm p σ := by
  -- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue determined by ν
  have : Function.Injective (@OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν K inferInstance) := by rintro ⟨⟩ ⟨⟩ e; cases e; rfl
  exact this (AbsoluteValue.ext h)

lemma nv_finite (u : FinPlace K) : ExactCosts.FinitePlace (nv u) := by
  obtain ⟨⟨(_ | p), σ⟩, e⟩ := Emb.place_surjective (.fin u)
  · simp [Emb.place_none] at e
  let τ : Emb K := ⟨some p, σ⟩
  refine ⟨p, τ.cHom, (nv_eq u p τ.cHom fun k => ?_).symm⟩
  change (Place.fin u).abv k = _
  rw [Emb.norm_cHom, ← e, Emb.place_abv]

/-- View a Portion as a Tray. -/
def serve (d : EmbeddingChoices K) (D : Portion B t) : Tray B t d where
  arch a := { law := D.law (d.emb a), kind := D.kind _ }
  finite u := D.finite _ (nv_finite u)

end

structure ScaleActs : Prop where
  nv_injective {K : Type} [Field K] [NumberField K] : Function.Injective (nv (K := K))
  finite_iff {K : Type} [Field K] [NumberField K]
      (c : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue K) : ExactCosts.FinitePlace c ↔ ∃ u, nv u = c
  weigh_size {K : Type} [Field K] [NumberField K] {X : Type} [Fintype X] (x : X → K)
      (b : RPlace) :
      (𝔼 σ : K →+* completedAt b, Real.log (size b (σ ∘ x))) =
        ∑ᶠ v : Place K, if v.base = b then v.weight * Real.log (F v x) else 0
  weigh_ask {K : Type} [Field K] [NumberField K] {X : Type} {B : ConicProfile K} {t : ℝ} (d : EmbeddingChoices K)
      (D : Portion B t) [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → K)
      (b : RPlace) :
      D.mean b L x =
        ∑ᶠ v : Place K, if v.base = b then v.weight * (serve d D).ask v L x else 0
  serve_surjective {K : Type} [Field K] [NumberField K] {B : ConicProfile K} {t : ℝ} [IsTotallyComplex K]
      (d : EmbeddingChoices K) :
      Function.Surjective (serve (B := B) (t := t) d)
  pf_iff {K : Type} [Field K] [NumberField K] {B : ConicProfile K} {t : ℝ} (d : EmbeddingChoices K)
      (D : Portion B t) :
      D.PF ↔ (serve d D).PF
  eventually_F {K : Type} [Field K] [NumberField K] {X : Type} [Fintype X] {x : X → K}
      (hx : x ≠ 0) :
      ∀ᶠ v : Place K in cofinite, F v x = 1

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests
