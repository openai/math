module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Contest
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Interpolation from trial data

Last step of the trial estimate. We use bare scores of X positions
(the charges of their offers in Y). Hypotheses to be supplied by the
positive-grid argument:
* change-of-score bound for paid steps;
* high alternating sum of score differences approximates gate value.

Gallery identifies the scores via f on Euler characteristics, so we
can compute all the score differences using one polynomial and then
use Growth to force an exact monomial.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink

variable {X : Type*}

private def complexify (f : (X → ℝ) →ₗ[ℝ] ℝ) : (X → ℂ) →ₗ[ℂ] ℂ where
  toFun z := ⟨f (fun i => (z i).re), f (fun i => (z i).im)⟩
  map_add' z w := by
    apply Complex.ext
    · exact f.map_add _ _
    · exact f.map_add _ _
  map_smul' r z := by
    let a i := (z i).re
    let b i := (z i).im
    apply Complex.ext
    · simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re]
      change f (r.re • a - r.im • b) = r.re * f a - r.im * f b
      rw [map_sub, map_smul, map_smul]
      rfl
    · simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_im]
      change f (r.re • b + r.im • a) = r.re * f b + r.im * f a
      rw [map_add, map_smul, map_smul]
      rfl

private theorem lift_real {P : Type*} [AddCommGroup P] [Module ℂ P] (V : Submodule ℂ P)
    [FiniteDimensional ℂ V] (χ : X → P) (hχ : ∀ x, χ x ∈ V)
    (f : (X → ℝ) →ₗ[ℝ] ℝ) :
    ∃ q : P, ∀ (l : P →ₗ[ℂ] ℂ) (w : X → ℝ), (∀ x, l (χ x) = w x) → l q = f w := by
  let b := Module.finBasis ℂ V
  let y (x) : V := ⟨χ x, hχ x⟩
  let a (i) (x) := b.repr (y x) i
  refine ⟨∑ i, complexify f (a i) • (b i : P), fun l w hw => ?_⟩
  have h : ∑ i, l (b i) • a i = fun x => (w x : ℂ) := by
    funext x
    rw [← hw, Finset.sum_apply]
    have := congrArg (l.comp V.subtype) (b.sum_repr (y x))
    rw [map_sum] at this
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
    rw [map_smul]
    exact mul_comm _ _
  have H := congrArg (complexify f) h
  have : complexify f (fun x => (w x : ℂ)) = f w := by
    apply Complex.ext
    · rfl
    · exact f.map_zero
  rw [map_sum, this] at H
  rw [map_sum, ← H]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul]
  exact mul_comm _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink

open Pair Finset
open scoped Ac

universe u v

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M ι : Type} [GeneralizedBooleanAlgebra M] [Finite ι]
  {x : Hall.{u} S} {y : Hall.{v} S}
  {g : Game x y M ι} {Ω : M} {r : TicketRun x y ι}

open Euler Filter MvPolynomial

variable {paired value size : ℝ}

theorem skate (h : Good g) (hg : Gallery g Ω paired) (hs : Growth g Ω)
    (hw : Works g Ω r value size)
    (score : x.ix → ℝ)
    (offers : ∀ j, ∃ u : g.d.OfferAt j, g.d.Offered Ω u ∧
      score j = g.ψ (y.cat.unpack u.tgt))
    (change_bound : ∀ {b tax}, Ticket g b tax →
      ∀ {s t} (step : Step ι s t), Pays g b step →
      |score s - score t| ≤ tax * (g.d.mass b.box t Ω - g.d.mass b.box s Ω))
    (bridge : |(∑ k ∈ range r.last, (-1) ^ k * (score (r.paid k) -
      score (r.plain (k+1)))) - size * value| ≤ loss g Ω r) :
    |r.fee ^ g.m * paired - factor g * (size * value)| ≤ |factor g| * loss g Ω r := by
  obtain ⟨f,w,dif,fw,agrees⟩ := hg
  have val j : score j = f (x.atom j).euler := by
    obtain ⟨u,hu,hj⟩ := offers j
    rw [agrees hu, hj]

  obtain ⟨n,hn⟩ := h.degree
  obtain ⟨q,hq⟩ := lift_real (restrictTotalDegree ι ℂ n) g.χ
    (fun Z => (mem_restrictTotalDegree ..).mpr (hn Z)) f
  have pair : eval 0 (diff g.symbol q) = paired := by
    rw [← fw]
    exact hq ((aeval 0).toLinearMap.comp (diff g.symbol)) w dif

  let p := feeDelta g.i g.axis q
  have step_value {b s t} (step : Step ι s t) (hp : Pays g b step) :
      (step.weight : ℂ) * eval step.pos p = ↑(score s - score t) := by
    rw [eval_feeDelta, mul_sub, Complex.ofReal_sub, val s, val t]
    congr 1
    · exact hq ((step.weight : ℂ) • (aeval step.pos).toLinearMap)
        _ (fun Z => (hp.paid Z).symm)
    · exact hq ((step.weight : ℂ) • (aeval (feeStep g step.pos)).toLinearMap)
        _ (fun Z => (hp.earlier Z).symm)

  obtain ⟨c,hc⟩ : ∃ c : ℂ, p = c • X g.i ^ g.m := by
    obtain ⟨C,growth⟩ := hs
    apply fee_monomial (k := C)
    intro z hz
    obtain ⟨u,hz⟩ := growth _ hz
    refine ⟨u,hz.mono ?_⟩
    rintro l ⟨s,t,step,b,tax,pos,wt,tic,pays,le⟩
    have v := step_value step pays
    rw [wt, Complex.ofReal_one, one_mul] at v
    rw [← pos, v, Complex.norm_real, Real.norm_eq_abs]
    exact (change_bound tic step pays).trans le
  have cr : paired = factor g * c.re := by
    have := congrArg Complex.re (pair.symm.trans (h.normal.read hc))
    simpa [factor, mul_assoc] using this
  have val_high (k : ℕ) (hk : k < r.last) :
      score (r.paid k) - score (r.plain (k+1)) =
        (r.step k).weight * (c.re * r.fee ^ g.m) := by
    have v := step_value _ (hw.step k hk)
    rw [hc, eval_smul, map_pow, eval_X, hw.step_fee k hk, ← Complex.ofReal_pow] at v
    simpa [smul_eq_mul, -Complex.ofReal_pow] using congrArg Complex.re v.symm

  refine le_trans ?_ (mul_le_mul_of_nonneg_left bridge (abs_nonneg _))
  have sum :
      ∑ k ∈ range r.last, (-1) ^ k * (score (r.paid k) - score (r.plain (k+1))) =
        c.re * r.fee ^ g.m := by
    conv => rhs; rw [← one_mul (c.re * _), ← hw.weight, sum_mul]
    exact sum_congr rfl fun k hk => by rw [val_high k (mem_range.mp hk), mul_assoc]
  rw [sum, ← abs_mul, cr]
  apply le_of_eq
  congr 1
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink
