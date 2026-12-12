module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Period
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.API
public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiScheme
import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeRank
import OAI.NumberTheory.Transcendence.LinearAlgebra.SpanMap
import OAI.NumberTheory.Transcendence.Eff.Approx
import OAI.NumberTheory.Transcendence.Eff.Vector
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Effective bases for de Rham cohomology

After obtaining effective periods (including numerical approximation),
we can search for linearly independent classes. We also know the dimension
via comparison.
-/

namespace OAI.NumberTheory.Transcendence.Effective

open AlgebraicGeometry Geo Cell Module
open scoped _root_.OAI.NumberTheory.Transcendence.Effective.Vector

private lemma semi_li_apx [ESABase] :
    Can (INPUT m n : ℕ, ALL v : Fin m → Fin n → ℂ,
      (INPUT i j, apx (v i j)) ⟶ₑ semi (LinearIndependent ℂ v)) := by
  eff_intro' m n v
  eff_apply apx.semi_pred _ v (fun x => LinearIndependent ℂ x)
    (fun h => LinearIndependent.eventually h)
  · eff
  · eff
  · simp only [Fintype.linearIndependent_iff]
    esa_eff

public theorem EDR.assemblyStep [EDRSemi] [EDRPeriod] [Comparison]
    [AnSA] [FullMapAPI] [FreeAbAPI] [BettiCompute] (approx : KZApprox) :
    EDR where
  vector := by
    unfold KZApprox at approx
    eff_intro' K +_ +h X i
    eff_obtain s := h
    eff_basis n b : ℚ, X.HB (Sp.pt s) ℚ i
    let B := X.castBasis (Sp.pt s) i ℚ ℂ b
    have := X.finite_HD s i
    eff_apply Vector.vector_of_finrank_li
    · eff
    · eff
    · eff
    · eff
    · rw [← (X.isBC_period s i).finrank_eq, finrank_eq_card_basis B, Fintype.card_fin]
      eff
    eff_intro m v
    rw [← (X.isBC_period s i).linearIndependent_comp_iff,
      ← B.equivFun.toLinearMap.linearIndependent_iff_of_injOn B.equivFun.injective.injOn]
    eff_apply semi_li_apx
    · eff
    · eff
    eff_intro k j
    eff_change apx (B.repr (X.period s i (v k)) j)
    eff_apply apx.of_approxC
    eff_apply approx
    unfold B
    eff

end OAI.NumberTheory.Transcendence.Effective
