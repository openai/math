module

public import OAI.NumberTheory.Langlands.RS.PairAPI
public import OAI.NumberTheory.Langlands.StrongAPI
public import OAI.NumberTheory.Langlands.RS.WeakFE.WeakAPI
import OAI.NumberTheory.Langlands.RS.WeakAlgebra
import OAI.NumberTheory.Langlands.EpsilonFactors
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-! Upgrade the incomplete FE after tempering. -/

open Filter
open scoped ComplexConjugate

namespace OAI.NumberTheory.Langlands.RS

variable {F : Type} [Field F] [NumberField F] {D E : EulerData F}

private lemma to_completed {w : ℂˣ}
    (hd : D.HasContinuation) (he : E = D.bar)
    (h : D.archFactor * D.L = MerUnits.const w *
      (D.conductorFactor.reflect 1 / D.conductorFactor) *
      (E.archFactor * E.L).reflect 1) :
    D.HasFE w ∧
      ∀ s, D.completedCentered s = w * E.completedCentered (1-s) := by
  subst E
  have h' : D.completed = MerUnits.const w * D.bar.completed.reflect 1 := by
    unfold EulerData.completed
    rw [mul_assoc, h, mul_assoc D.bar.conductorFactor, map_mul _ D.bar.conductorFactor,
      EulerData.conductorFactor_bar, ← mul_assoc, ← mul_assoc, mul_comm D.conductorFactor,
      mul_assoc (MerUnits.const w) D.conductorFactor, mul_div_cancel, mul_assoc]
  rw [hd.completed_bar] at h'
  have fe : D.HasFE w := by
    refine EulerData.hasFE_of_eqn fun s => ?_
    simpa using congrArg (fun f : MerUnits => f s) h'
  refine ⟨fe, fun s => ?_⟩
  rw [hd.completedCentered_bar]
  simpa using fe.eqn_centered s

public theorem strong_of_weak [WeakFE F] [PairTheory F]
    (hsph : ∀ {n} (π : UCusp F n), π.loc.SphericalAE)
    (hdual : ∀ {n} (π : UCusp F n), π.dual.loc = π.loc.dual)
    (hcond : ∀ᶠ v : FinPlace F in cofinite, (stdCharacter (Place.finite v).Comp).conductor = 0) :
    StrongFE F where
  law π τ hπ hτ := by
    have law := PairTheory.law π.loc τ.loc hπ hτ (hsph π) (hsph τ)
    let A : Datum F := ⟨π.pair τ, (π.pair τ).bar, fun v => pairGamma (π.loc v) (τ.loc v)⟩
    have hg : A.Good := by
      filter_upwards [eventually_off_finset
        ((hsph π).and ((hsph τ).and hcond))] with S hS
      obtain ⟨hd,he,h⟩ := WeakFE.eqn π τ S hS A.fwd A.bwd
        (fun v hv => law.roots v (hS v hv).1 (hS v hv).2.1) (fun _ _ => rfl)
      exact ⟨hd.omit _, he.omit _, h⟩
    have hcorr : A.correction = fun v => pairEpsilon (π.loc v) (τ.loc v) := by
      funext v
      simp only [A, Datum.correction, law.gamma]
      rw [div_mul_cancel, mul_div_cancel_right]
    have dual : π.dual.pair τ.dual = (π.pair τ).bar := by
      unfold UCusp.pair
      rw [hdual, hdual, law.dual]
    have ratio : (π.pair τ).archFactor * (π.pair τ).L =
        (∏ᶠ v, pairEpsilon (π.loc v) (τ.loc v)) *
          ((π.dual.pair τ.dual).archFactor * (π.dual.pair τ.dual).L).reflect 1 := by
      have hh := hg.finish (by rw [hcorr]; exact law.cofinite)
      rw [hcorr] at hh
      rw [mul_comm, mul_comm (π.dual.pair τ.dual).archFactor, mul_comm (∏ᶠ _, _), dual]
      exact hh
    have hh := ratio
    rw [law.product] at hh
    obtain ⟨fe,eqn⟩ := to_completed hg.fwd dual hh
    exact ⟨ratio, hg.fwd, fe, eqn, fe.eqn_centered⟩

end OAI.NumberTheory.Langlands.RS
