module

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Band
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sunny

/-!
# Time widening
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


lemma Quick.swell {f : ℝ → ℝ} (h : Quick f) :
    ∃ g, Quick g ∧ ∀ t : ℝ, ∀ R : ℝ, 1 ≤ R → f (R*t) ≤ g t := by
  let s t := (fun R => f (R*t)) '' Ici 1
  have non t : (s t).Nonempty := nonempty_Ici.image _
  refine ⟨fun t => sSup (s t), ?_, fun t R hR => le_csSup ?_ ⟨R,hR,rfl⟩⟩
  · intro n
    obtain ⟨c,hc⟩ := h n
    refine ⟨max c 0, fun t => (le_div_iff₀' (by positivity)).mp ?_⟩
    apply csSup_le (non t)
    rintro _ ⟨R,(hR : 1 ≤ R),rfl⟩
    change f (R*t) ≤ _
    calc
      _ ≤ max c 0 / (1+|R*t|)^n :=
        (le_div_iff₀' (by positivity)).mpr ((hc _).trans (le_max_left ..))
      _ ≤ _ := by
        have : |t| ≤ |R*t| := by
          rw [abs_mul]
          exact le_mul_of_one_le_left (abs_nonneg _) (hR.trans (le_abs_self _))
        gcongr
  · obtain ⟨c,hc⟩ := h 0
    exact ⟨c,by rintro _ ⟨u,_,rfl⟩; simpa using hc (u*t)⟩

/-- Smooth time pulse. -/
abbrev Smooth (u : Pulse) := ContDiff ℝ (⊤ : ℕ∞) u

def swell (u : Pulse) (R : ℝ) : Pulse :=
  if h : R = 0 then u else Pulse.mk (fun x => u (R⁻¹*x))
    (u.signal.comp_homeomorph (Homeomorph.mulLeft₀ _ (inv_ne_zero h)))

variable {u : Pulse}

lemma Smooth.swell (hu : Smooth u) (R) : Smooth (swell u R) := by
  unfold Cel.swell
  split
  · exact hu
  · exact hu.comp (show ContDiff ℝ (⊤ : ℕ∞) (fun x => R⁻¹*x) by fun_prop)

lemma Sunny.swell (hu : Sunny u) (R) : Sunny (swell u R) := by
  unfold Cel.swell
  split
  · exact hu
  · exact fun _ => hu _

set_option backward.isDefEq.respectTransparency.types false in
lemma swell_coe {R} (hR : 0 < R) : ⇑(swell u R) = fun x => u (R⁻¹*x) := by
  simp [swell,hR.ne']

lemma swell_ft {R} (hR : 0 < R) (t) : angFT (swell u R) t = R • angFT u (R*t) := by
  rw [swell_coe hR,angFT_comp_mul_left (inv_ne_zero hR.ne'), abs_of_pos (inv_pos.mpr hR),
    inv_inv,div_inv_eq_mul,mul_comm t]

lemma Quick.square {f : ℝ → ℝ} (h : Quick f) (hf : 0 ≤ f) : Quick (fun t => f t ^ 2) := by
  obtain ⟨c,hc⟩ := h 0
  simp only [pow_zero,one_mul] at hc
  exact (h.mul ((hf 0).trans (hc 0))).mono
    fun t => by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hc t) (hf t)

lemma swell_off (hu : Smooth u) {d : ℝ} (hd : 0 < d) :
    ∃ g, Quick g ∧ ∀ t, d ≤ |t| → ∀ R, 1 ≤ R → R * ‖angFT (swell u R) t‖^2 ≤ g t := by
  obtain ⟨g,hg,h⟩ := (((Quick.ft hu u.signal.hasCompactSupport).square
    (fun _ => norm_nonneg _)).weight 3).swell
  refine ⟨_,hg.mul (show 0 ≤ (d^3)⁻¹ by positivity), ?_⟩
  intro t ht R hR
  have h0 : 0 < R := by linarith
  rw [swell_ft h0,norm_smul,Real.norm_of_nonneg h0.le,le_inv_mul_iff₀ (by positivity)]
  refine le_trans ?_ (h t R hR)
  rw [show d^3 * (R*(R*‖angFT u (R*t)‖)^2) = (R*d)^3 * ‖angFT u (R*t)‖^2 by ring,
    abs_mul, abs_of_pos h0]
  gcongr
  nlinarith

lemma Smooth.smul (hu : Smooth u) (c : ℝ) : Smooth (c • u) := by
  change ContDiff ℝ _ (fun x => c • u x)
  exact contDiff_const.fun_smul hu

lemma hill {a b : ℝ} (ha : 0 < a) (hb : a < b) :
    ∃ u : Pulse, Smooth u ∧ Sunny u ∧ (∀ x, |x| ≤ a → u x = 1) ∧
      ∀ x, u x ≠ 0 → |x| < b := by
  let f : ContDiffBump (0:ℝ) := ⟨a,b,ha,hb⟩
  have h : IsSignal (fun x => (f x : ℂ)) :=
    (IsSignal.of_continuous f.continuous f.hasCompactSupport).map Complex.continuous_ofReal rfl
  refine ⟨Pulse.mk _ h,Complex.ofRealCLM.contDiff.comp f.contDiff,
    fun _ => ⟨f.nonneg,rfl⟩,?_,?_⟩
  · intro x hx
    rw [Pulse.coe_mk,f.one_of_mem_closedBall,Complex.ofReal_one]
    simpa [f,Metric.mem_closedBall]
  · intro x hx
    have : x ∈ support f := by simpa using hx
    rw [f.support_eq] at this
    simpa [Metric.mem_ball,f] using this

lemma Sunny.chord {f : Frame L} (hu : Sunny u) (hf : Sunny f) :
    Sunny (chord u f) := fun _ => mul_nonneg (hu _) (hf _)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
