module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SingularDrift
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.OutputStatistics

/-!
# Drift at a spot

As in MetricFlow; from WholeProof, StripeProof.
Also Golf route sharing this drift calculation for the
constant-across-spots case.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL Presentation
open scoped BigOperators

section

variable {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q]
variable {F : ThermalInput} {n : ℕ}

open Spectrum in
private def matrixControlLaws {i : F.ι} (g : Site F n i → ComplexGL Q) :
    LogSVD (spread F n i g).val :=
  ⟨fun x => ∑ j, pitch (g j) (x j),
    _, _, (uni_spread fun j => uni_stageLeft (g j)).2,
    (uni_spread fun j => uni_stageRight (g j)).2, by
    let d j x := (pitch (g j) x : ℂ)
    have e : spread F n i g =
        spread F n i (fun j => stageLeft (g j)) * wave (fun x => ∑ j, d j (x j)) *
        spread F n i (fun j => stageRight (g j)) := by
      rw [← spread_wave d, ← map_mul, ← map_mul]
      exact congrArg _ (funext fun j => svd (g j))
    rw [e]
    simp [keys, d]⟩

public lemma spread_pitch {i : F.ι} (g : Site F n i → ComplexGL Q) :
    ∃ e : Equiv.Perm (F.page n Q i),
      ∀ x, pitch (spread F n i g) x = ∑ j, pitch (g j) (e x j) :=
  pitches (ComplexGL.stave _) (matrixControlLaws g)

public lemma spread_sd {i : F.ι} (g : Site F n i → ComplexGL Q) :
    sd (pitch (spread F n i g)) =
      sd (fun x : F.page n Q i => ∑ j, pitch (g j) (x j)) :=
  sd_pitch (matrixControlLaws g)

omit [DecidableEq Q] in
public lemma expect_site {i : F.ι} (j : Site F n i) (d : Q → ℝ) :
    (𝔼 x : F.page n Q i, d (x j)) = 𝔼 q, d q := by
  let e : F.page n Q i ≃ Q × ({k // k ≠ j} → Q) := Equiv.piSplitAt j (fun _ => Q)
  rw [Fintype.expect_equiv e (fun x => d (x j)) (d ∘ Prod.fst) (fun _ => rfl),
    ← Finset.univ_product_univ, Finset.expect_product]
  simp

public lemma drone_spread {i : F.ι} (g : Site F n i → ComplexGL Q) :
    drone (spread F n i g) = ∑ j, drone (g j) := by
  rw [drone_pitch (matrixControlLaws g)]
  change (𝔼 x : F.page n Q i, ∑ j, pitch (g j) (x j)) = _
  rw [Finset.expect_sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    (expect_site j _).trans (drone_pitch (stave (g j))).symm

end

namespace SpotPulse

variable {F : ThermalInput} {n : ℕ} {i : F.ι}
variable {Q : Type} [Fintype Q] [Nonempty Q]

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation

private lemma avg (f : Q → ℝ) : (Law.uniform Q).avg f = 𝔼 q, f q := by
  rw [Law.avg_uniform, Finset.expect_eq_sum_div_card, Finset.card_univ, smul_eq_mul]; ring

public lemma second (d : Site F n i → Q → ℝ) (h : ∀ s, (𝔼 q, d s q) = 0) :
    (𝔼 x : F.page n Q i, (∑ s, d s (x s))^2) = ∑ s, 𝔼 q, d s q ^ 2 := by
  let e : F.page n Q i ≃ (Site F n i → Q) := Equiv.refl _
  rw [Fintype.expect_equiv e (fun x => (∑ s, d s (x s))^2) (fun x => (∑ s, d s (x s))^2) (fun _ => rfl)]
  have u : Law.uniform (Site F n i → Q) = Law.pi (fun _ => Law.uniform Q) := by
    exact Law.ext fun _ => by simp
  simp_rw [← avg]
  rw [u]
  exact Powder.pi_second _ _ fun s => (avg _).trans (h s)

private lemma second_sd (d : Site F n i → Q → ℝ) :
    sd (fun x : F.page n Q i => ∑ s, d s (x s)) ^ 2 = ∑ s, sd (d s) ^ 2 := by
  simp_rw [sd_sq]
  rw [← second (fun s => center (d s)) (fun s => center_mean _)]
  simp [center, Finset.expect_sum_comm, fun s => expect_site s (d s), Finset.sum_sub_distrib]

public lemma site_pos (F : ThermalInput) (n : ℕ) (i : F.ι) : Nonempty (Site F n i) := by
  have := F.b_pos i
  exact ⟨⟨0, by unfold pageLen; positivity⟩⟩

public lemma split (e : F.b.t = F.b.step) (d : Site F n i → ℝ) :
    F.b.t i ^ 2 * ∑ s, d s = 2 ^ n * 𝔼 s, d s := by
  rw [← Finset.card_smul_expect, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  congr 1
  rw [e]
  have h := congrArg (· ^ 2) (step_len F n i)
  rwa [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h

-- also useful for scalar controls
public lemma weight (e : F.b.t = F.b.step) [DecidableEq Q] (g : Site F n i → ComplexGL Q) :
    (F.b.t i * sd (pitch (spread F n i g)))^2 = 2^n * 𝔼 s, sd (pitch (g s))^2 := by
  rw [spread_sd, mul_pow, second_sd (fun s => pitch (g s)), split e]

end SpotPulse

private lemma drift_wind_via_spread : type_of% @drift_wind := by
  intro Q _ _ _ F n g i
  rw [drift,wind_apply,spread_sd,mul_assoc]
  congr 1
  rw [← Real.sqrt_sq (sd_nonneg _),
    SpotPulse.second_sd (fun _ : Site F n i => pitch (g i))]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (sd_nonneg _)]

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
