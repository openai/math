module

public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Profiles
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Disc
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Transverse arcs on shrinking discs

Triangular factorization near the center gives a horizontal family of automorphisms tending to
the identity. This family presents the active flags of the arc on shrinking discs and verifies
the interpolation criterion with the dormant flag fixed.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.Variation

open Matrix Filter Topology Metric MovingFlags
open scoped Matrix.Norms.Operator

variable {ι I : Type} {u : Ultrafilter ι}
variable [Fintype I] [DecidableEq I]
variable {r : ι → ℂ}
variable {K S : LogScale u}

private lemma zoom (hr : Tendsto r u (𝓝 0)) {p : ℂ → Prop}
    (h : ∀ᶠ z in 𝓝 0, p z) :
    ∀ᶠ i in u, ∀ z ∈ closedBall (0 : ℂ) 1, p (r i * z) := by
  obtain ⟨ε, he, h⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [hr.eventually (Metric.ball_mem_nhds _ he)] with i hi
  intro z hz
  apply h
  rw [dist_zero_right, norm_mul]
  rw [dist_zero_right] at hi
  rw [mem_closedBall, dist_zero_right] at hz
  exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hi

lemma tends_zoom (hr : Tendsto r u (𝓝 0)) (z : DiscPoints ι) :
    Tendsto (fun i => r i * z i) u (𝓝 0) :=
  tendsto_def.mpr fun _ h => (zoom hr h).mono fun i hi => hi _ (z i).property

private lemma tiny_zoom (d : I → ℤ)
    (g : ℂ → Matrix I I ℂ) (hr : Tendsto r u (𝓝 0))
    (h₀ : g 0 = 1) (h : AnalyticAt ℂ g 0)
    (hs : ∀ᶠ z in 𝓝 0, ShiftHomog d d 1 ((g z)⁻¹ * deriv g z)) :
    Interpolation.ShrinkingDisk u d (fun i z => g (r i * z)) where
  horiz := by
    filter_upwards [zoom hr (h.eventually_analyticAt.and hs)] with i hi
    have hm (z : ℂ) : AnalyticAt ℂ (fun w => r i * w) z :=
      analyticAt_const.mul analyticAt_id
    refine ⟨fun z hz => (hi z hz).1.comp (hm z), ?_⟩
    intro z hz
    obtain ⟨ha, hs⟩ := hi z hz
    have he : deriv (fun w => g (r i * w)) z =
        deriv (fun w => r i * w) z • deriv g (r i * z) :=
      deriv.scomp z ha.differentiableAt (hm z).differentiableAt
    erw [he, Matrix.mul_smul]
    exact hs.smul _
  small ε he := by
    apply zoom hr (p := fun z => ‖g z - 1‖ ≤ ε)
    have hc : Tendsto g (𝓝 0) (𝓝 1) := h₀ ▸ h.continuousAt
    filter_upwards [(Metric.tendsto_nhds.mp hc) ε he] with z hz
    rw [← dist_eq_norm]
    exact hz.le

variable {A : Arc I} {G : Frame I ℂ}

lemma lit_alongArc {N : ℕ} (d : WeightScale K)
    (hg : G.SplitsWeights) (ha : A.Transverse)
    (hG : ∀ i, G.degree i ≤ N) (hA : ∀ i, A.degree i ≤ N)
    (hr : Tendsto r u (𝓝 0)) :
    Interpolable d S N (fun z => alongArc u G A (fun i => r i * z i)) := by
  obtain ⟨g, h₀, h, hs⟩ := ha.flatten
  have tiny : Interpolation.ShrinkingDisk u (fun i => (A.degree i : ℤ)) (fun i z => (g (r i * z)).val) :=
    tiny_zoom _ _ hr (congrArg Units.val h₀) h (hs.mono fun z hz => by
      rw [← Matrix.coe_units_inv]
      exact hz.2.1)
  let b : HorizontalDisc u I := ⟨A.degree, fun i z => g (r i * z), tiny⟩
  let C := ((A.atPt 0).map (constGerm u)).basis
  have hm : S.Guard .sub C := ⟨LogScale.All.constGerm (A.mat 0), LogScale.All.constGerm (A.coor 0)⟩
  refine Interpolable.stationaryDorm ?_ (fun _ _ => rfl) (fun _ _ => rfl) b C hm.toMild ?_
  · intro z
    exact (tame_alongArc hg ha.1 hG hA (tends_zoom hr z)).dial d
  · refine ⟨fun _ => rfl, fun z => ?_⟩
    rw [Units.val_mul, HorizontalDisc.see_val]
    let s (i) := r i * z i
    change PreservesFlag A.degree A.degree ((trail u A s).coor *
      ((A.mat 0).map (constGerm u) * matrixGerm u (fun i => (g (s i)).val)))
    rw [trail_coor, ← matrixGerm_const, ← matrixGerm_mul, ← matrixGerm_mul]
    intro i j hij
    exact Germ.coe_eq.mpr (((tends_zoom hr z).eventually hs).mono fun k h => h.2.2 hij)

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.Variation
