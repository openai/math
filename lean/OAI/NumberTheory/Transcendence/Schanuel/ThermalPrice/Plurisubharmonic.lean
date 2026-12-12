module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Estimates
public import OAI.Analysis.Harmonic.Poisson

/-!
Thermal disk subharmonicity at nonzero.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open Metric

theorem Thermal.psh_log {t} (P : Thermal t)
    {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X)
    {f : ℂ → X → ℂ} {s : Set ℂ}
    (hc : ∀ i, ContinuousOn (fun z => f z i) s)
    (hd : ∀ i, DifferentiableOn ℂ (fun z => f z i) (interior s))
    (hn : ∀ z ∈ s, f z ≠ 0) :
    Subharmonic (fun z => P.log L (f z)) s := by
  cases nonempty_fintype X
  refine Subharmonic.of_compare (((P.continuous L).comp_continuousOn
    (continuousOn_pi.mpr hc)).log (fun z hz => (P.pos L (hn z hz)).ne')) ?_
  intro c r hr hs F hF h
  let φ := fun z => Complex.exp (-(F z) / (t:ℂ)) • f z
  have hφ : DiffContOnCl ℂ φ (ball c r) :=
    ⟨((hF.differentiableOn.mono ball_subset_closedBall).neg.div_const _).cexp.smul
      ((differentiableOn_pi.mpr hd).mono (interior_maximal (ball_subset_closedBall.trans hs) isOpen_ball)),
     (by
       rw [closure_ball c hr.ne']
       exact (hF.continuousOn.neg.div_const _).cexp.smul ((continuousOn_pi.mpr hc).mono hs))⟩
  have iff (z : ℂ) (hz : z ∈ closedBall c r) :
      P.ρ L (φ z) ≤ 1 ↔ P.log L (f z) ≤ (F z).re := by
    unfold φ
    rw [P.smul, Complex.norm_exp, Complex.div_ofReal_re, Complex.neg_re,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, div_mul_cancel₀ _ P.tpos.ne',
      ← P.exp_log L (hn z (hs hz)), ← Real.exp_add, Real.exp_le_one_iff, add_comm, ← sub_eq_add_neg, sub_nonpos]
  have c0 := mem_closedBall_self (x := c) hr.le
  exact (iff c c0).mp (P.disk L hr hφ
    (fun z hz => (iff z (sphere_subset_closedBall hz)).mpr (h z hz).le) c0)

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
