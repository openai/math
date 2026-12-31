module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Polar.Twin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermCylinderAPI
public import OAI.NumberTheory.Langlands.Polarize.Curve
import OAI.NumberTheory.Langlands.Horizon

/-!
# Polarized maxima in germ windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Polar

open ArithmeticIntersections Arith Set Filter Topology
open scoped Ac
variable {R : Arith} {v : Place R} {A : R.Bundle} {d : ℝ}

open Polarize

def curve (e : v.Eval) (E : Win v d A) (x : ℝ) : ℝ :=
  length e E ((1 - x) * d) / d

theorem mem {x : ℝ} (hd : 0 < d) (hx : x ∈ Icc 0 1) : (1 - x) * d ∈ Icc 0 d :=
  ⟨mul_nonneg (sub_nonneg.mpr hx.2) hd.le, mul_le_of_le_one_left hd.le (sub_le_self _ hx.1)⟩

section
variable [SlopeTensor R] (e : v.Eval)

theorem peak (E : Win v d A) (hd : 0 < d) {x : ℝ} (hx : x ∈ Icc 0 1) :
    Peak (curve e E) (alpha e E ((1 - x) * d)) x := by
  refine ⟨hx, fun {y} hy => (mul_le_mul_iff_left₀ hd).mp ?_⟩
  rw [sub_mul, sub_mul (curve e E x), curve, curve, div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne']
  linarith only [alpha_max e E (mem hd hx) (mem hd hy)]

theorem step (E : Win v d A) (hd : 0 < d) (ha : A.rank = 1) (b : Bool) :
    Step (curve e E) (curve e (if b then meet E else join E)) b := by
  intro x hx
  refine ⟨_, by simpa only [ha] using alpha_mem e E (mem hd hx), peak e E hd hx, ?_⟩
  have := peak e (if b then meet E else join E) hd hx
  cases b
  · rwa [ite_eq_right Bool.false_ne_true, alpha_join e ha E (mem hd hx)] at this
  · rwa [ite_eq_left rfl, alpha_meet e ha E (mem hd hx)] at this

end

variable {P : PrimePlaces R} {γ : ReturnGerm P}

/-- Normalized prefix curve. -/
def prefixCurve (E : γ.Cut A d) (x : ℝ) : ℝ :=
  rk (E ⊓ γ.mark A d ((1 - x) * d)) / d

variable [GermCylinderAPI]

private abbrev Raw (P : PrimePlaces R) (A : R.Bundle) (d : ℝ) :=
  ∀ i : PIndex P, Win (P.place i.2.1) (d * deltaPrime i.2.1) A

private theorem lim (hd : 0 < d) (E : Raw P A d)
    (x : ℝ) (hx : x ∈ Icc 0 1) :
    Tendsto (fun i => curve i.2.evaluation (E i) x)
      γ.filter (𝓝 (prefixCurve (A := A) (d := d) (γ.cutOf E) x)) := by
  erw [prefixCurve, γ.mark_cutOf, min_eq_right (mem hd hx).2, ← γ.cutOf_inf]
  refine (((γ.depthValid A d).tendsto_rk _).div_const d).congr fun i => ?_
  rw [curve, ← mul_assoc, PPoint.scaledLen]
  apply (show ∀ a b c : ℝ, a / b / c = a / (c * b) by
    intros; simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc])

theorem prefixCurve_step [SlopeTensor R] (hd : 0 < d) (ha : A.rank = 1)
    (E : γ.Cut A d) (b : Bool) :
    let L := γ.left A A d E
    let R' := γ.right A A d E
    Step (prefixCurve E) (prefixCurve (if b then L ⊓ R' else L ⊔ R')) b := by
  obtain ⟨U,rfl⟩ := γ.surjective_cutOf E
  dsimp only
  rw [γ.left_cutOf, γ.right_cutOf, ← γ.cutOf_inf, ← γ.cutOf_sup]
  let U₀ : Raw P A d := U
  have hh (i : PIndex P) := step i.2.evaluation (U₀ i) (mul_pos hd (deltaPrime_pos _)) ha b
  cases b
  · rw [ite_eq_right Bool.false_ne_true]
    refine step_limit (lim hd U₀) (lim hd _) (Eventually.of_forall fun i => ?_)
    exact hh i
  · rw [ite_eq_left rfl]
    refine step_limit (lim hd U₀) (lim hd _) (Eventually.of_forall fun i => ?_)
    exact hh i

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Polar
