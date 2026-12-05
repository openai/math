module

public import OAI.Yamabe.Localization.SignProfiles
public import OAI.Yamabe.Monopole.OrbitLift
import OAI.Yamabe.Monopole.SpinorLiftLie
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace OAI

/-!
# Profiles on matter space

Their covariance and infinitesimal invariance.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section

namespace Yamabe.Localization.Sign

open Manifolds Monopole Set Metric
open Complex (I)
open scoped ContDiff
open CalibratedOrbit (regularOrbit plus minus)

public abbrev OrbitProfiles (p : Profiles Spinor) :=
  ProfileConditions p regularOrbit.orbit plus.orbit minus.orbit CalibratedOrbit.all

variable {p : Profiles Spinor} {H C ρ L : ℝ}

namespace OrbitProfiles

lemma all_eq : CalibratedOrbit.all = regularOrbit.orbit ∪ plus.orbit ∪ minus.orbit := by
  refine subset_antisymm ?_ (union_subset (union_subset regularOrbit.subset_all plus.subset_all)
    minus.subset_all)
  intro x hx
  obtain ⟨i, hi⟩ := CalibratedOrbit.mem_all.mp hx
  cases i
  · exact Or.inl (Or.inl hi)
  · exact Or.inl (Or.inr hi)
  · exact Or.inr hi

public lemma of_tube
    (htube : ∃ t > (0:ℝ), ∀ (i : CalibratedOrbit) (z : Spinor), infDist z i.orbit < t →
      ContDiffAt ℝ ∞ (fun x => infDist x i.orbit ^ 2) z)
    (H C : ℝ) (hρ : 0 < ρ) :
    ∃ p L, 1 ≤ L ∧ OrbitProfiles p H C ρ L := by
  obtain ⟨t, ht, htube⟩ := htube
  exact exists_profiles all_eq
    regularOrbit.orbit_isCompact plus.orbit_isCompact minus.orbit_isCompact
    regularOrbit.orbit_nonempty plus.orbit_nonempty minus.orbit_nonempty
    (CalibratedOrbit.orbit_disjoint (by decide)) (CalibratedOrbit.orbit_disjoint (by decide))
    (CalibratedOrbit.orbit_disjoint (by decide))
    ht (htube regularOrbit) (htube plus) (htube minus) H C hρ

/-- Invariance under the two continuous symmetries. -/
structure Stable (b : Spinor → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  gauge (k : CoveringGaugeGroup) (v : Spinor) : b (Spinor.gaugeLift k v) = b v
  phase (z : Circle) (v : Spinor) : b ((z:ℂ) • v) = b v

lemma deriv_zero (b : Spinor → ℝ) (hb : ContDiff ℝ ∞ b)
    (σ : ℝ → Spinor) {w v} (hσ : HasDerivAt σ w 0)
    (h0 : σ 0 = v) (hinv : ∀ t, b (σ t) = b v) :
    fderiv ℝ b v w = 0 := by
  have hd := (hb.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hσ
  rw [h0, show b ∘ σ = fun _ => b v from funext hinv] at hd
  exact hd.unique (hasDerivAt_const ..)

lemma Stable.deriv_act {b} (hb : Stable b) (x : GaugeAlgebra) (v : Spinor) :
    fderiv ℝ b v (Spinor.act x v) = 0 := by
  let A := Spinor.act x
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) A 0 := by
    simpa using! hasDerivAt_exp_smul_const A (0:ℝ)
  apply deriv_zero b hb.smooth (fun t => NormedSpace.exp (t • A) v)
  · simpa using hd.clm_apply (hasDerivAt_const 0 v)
  · simp
  · intro t
    have he : NormedSpace.exp (t • A) =
        (Spinor.gaugeLift (Lie.exp CoveringGaugeGroup (t • x))).toContinuousLinearMap := by
      rw [Spinor.gaugeLift_exp, map_smul]
    rw [he]
    exact hb.gauge _ _

lemma Stable.deriv_I {b} (hb : Stable b) (v : Spinor) :
    fderiv ℝ b v (I • v) = 0 := by
  have hd : HasDerivAt (fun t : ℝ => Complex.exp (t * I)) I 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const I).cexp
  apply deriv_zero b hb.smooth (fun t => Complex.exp (t * I) • v)
  · exact hd.smul_const v
  · simp
  · exact fun t => hb.phase (Circle.exp t) v

lemma Stable.deriv_corr {b} (hb : Stable b) (x : GaugeAlgebra) (t : ℝ) (v : Spinor) :
    fderiv ℝ b v (Spinor.act x v + t • I • v) = 0 := by
  rw [map_add, map_smul, hb.deriv_act, hb.deriv_I, smul_zero, add_zero]

variable (h : OrbitProfiles p H C ρ L)
include h

lemma stable_label : Stable p.label where
  smooth := h.label_smooth
  gauge k v := h.label_inv (plus.infDist_gaugeLift k v) (minus.infDist_gaugeLift k v)
  phase z v := h.label_inv (plus.infDist_phase z v) (minus.infDist_phase z v)

lemma stable_orbitCutoff : Stable p.orbitCutoff where
  smooth := h.orbitCutoff_smooth
  gauge k v := h.orbitCutoff_inv (regularOrbit.infDist_gaugeLift k v)
  phase z v := h.orbitCutoff_inv (regularOrbit.infDist_phase z v)

public lemma invariant (z : Circle) (k : CoveringGaugeGroup) (v : Spinor) :
    let w := (z:ℂ) • Spinor.gaugeLift k v
    p.label w = p.label v ∧ p.orbitCutoff w = p.orbitCutoff v := by
  dsimp only
  rw [h.stable_label.phase, h.stable_label.gauge, h.stable_orbitCutoff.phase, h.stable_orbitCutoff.gauge]
  exact ⟨rfl,rfl⟩

public lemma flip (z : Circle) (k : CoveringGaugeGroup) (v : Spinor) :
    let w := (z:ℂ) • Spinor.gaugeLift k (Spinor.j v)
    p.label w = -p.label v ∧ p.orbitCutoff w = p.orbitCutoff v := by
  intro w
  obtain ⟨h1, h2⟩ := h.invariant z k (Spinor.j v)
  exact ⟨h1.trans (h.label_flip (plus.infDist_j v) (minus.infDist_j v)),
    h2.trans (h.orbitCutoff_inv (regularOrbit.infDist_j v))⟩

public lemma deriv_corrected {x : GaugeAlgebra} {t : ℝ} {v u w : Spinor}
    (he : w = u + (Spinor.act x v + t • I • v)) :
    fderiv ℝ p.label v u = fderiv ℝ p.label v w ∧
    fderiv ℝ p.orbitCutoff v u = fderiv ℝ p.orbitCutoff v w := by
  rw [he, map_add, h.stable_label.deriv_corr, add_zero,
    map_add, h.stable_orbitCutoff.deriv_corr, add_zero]
  exact ⟨rfl,rfl⟩

end OrbitProfiles
end Yamabe.Localization.Sign

end

end OAI
