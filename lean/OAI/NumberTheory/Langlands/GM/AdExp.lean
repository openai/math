module

public import OAI.NumberTheory.Langlands.GM.RoyalBasic
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Differentiating conjugation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)


open NormedSpace
open scoped Matrix.Norms.Operator

lemma adG_mul (g h : Aˣ) (X : A) : adG (g*h) X = adG g (adG h X) := by
  simp [adG_apply, mul_assoc]

lemma adG_one (X : A) : adG 1 X = X := by simp [adG_apply]

lemma derivAd (X Y : A) (t : ℂ) :
    HasDerivAt (fun s : ℂ => adG (uexp (s•X)) Y) (adG (uexp (t•X)) (X*Y-Y*X)) t := by
  simp_rw [adG_apply, ← uexp_neg, ← smul_neg, val_uexp]
  convert ((hasDerivAt_exp_smul_const X t).mul_const Y).mul
    (hasDerivAt_exp_smul_const' (-X) t) using 1 <;> try rfl
  noncomm_ring

variable {X Y Z W : Matrix ι ι ℂ}

private lemma calcAd (X Y : A) (f : ℂ → A) (h0 : f 0 = Y)
    (h : ∀ t : ℂ, HasDerivAt f (adG (uexp (t•X)) (X*Y-Y*X)) t) (t : ℂ) :
    adG (uexp (t•X)) Y = f t := by
  have hh (s : ℂ) := (derivAd X Y s).sub (h s)
  simp only [sub_self] at hh
  have := is_const_of_deriv_eq_zero (fun s => (hh s).differentiableAt)
    (fun s => (hh s).deriv) t 0
  simpa [adG_one, h0, sub_eq_zero] using this

lemma adExp0 (h : Commute X Y) (t : ℂ) : adG (uexp (t•X)) Y = Y :=
  calcAd _ _ (fun _ => Y) rfl
    (fun s => by rw [h.eq, sub_self, map_zero]; exact hasDerivAt_const ..) t

lemma adExp1 (h : X*Y-Y*X = Z) (hc : Commute X Z) (t : ℂ) :
    adG (uexp (t•X)) Y = Y + t • Z := by
  refine calcAd _ _ (fun t => Y + t • Z) (by simp) (fun s => ?_) t
  rw [h, adExp0 hc]
  have hd := ((hasDerivAt_id' s).smul_const Z).const_add Y
  rw [one_smul] at hd
  exact hd

lemma adExp2 (h : X*Y-Y*X = Z) (h' : X*Z-Z*X = (2:ℂ) • W)
    (hc : Commute X W) (t : ℂ) :
    adG (uexp (t•X)) Y = Y + t • Z + (t*t) • W := by
  refine calcAd _ _ (fun t => Y + t • Z + (t*t) • W) (by simp) (fun s => ?_) t
  rw [h, adExp1 h' (hc.smul_right _)]
  have d := hasDerivAt_id' s
  have hd := ((d.smul_const Z).const_add Y).add ((d.mul d).smul_const W)
  simp only [one_smul, one_mul, mul_one, two_smul, smul_add, add_smul] at hd ⊢
  exact hd
