module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.PhaseDistance
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.DigitPhases
import OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Cylinder

/-! # Cylinder echo at reduced volume
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

namespace Meter.Laws

variable {A : Arena} [Fold A] {m : Meter A} {k : ℝ} {toll : ℝ → ℝ} (h : Laws m k toll)
include h

open OAI.NumberTheory.Transcendence.Schanuel

private lemma psh {l u : ℝ} (hl : l ≤ u)
    {X Q : Type} [Alphabet X] [Alphabet Q]
    {w : Q → ℂ} (sw : EvenList w)
    (p : ℂ → X → ℂ) (hp : ∀ x z, AnalyticAt ℂ (fun z => p z x) z) :
    OAI.Analysis.Harmonic.Subharmonic (fun z => m.fee u (A.anchor X l) (tone (p z) w)) Set.univ := by
  rw [← reread_const hl ()]
  have c : Continuous p := continuous_pi fun x =>
    continuous_iff_continuousAt.2 fun z => (hp x z).continuousAt
  exact {
    continuousOn := ((h.cont_reread hl _ sw).comp c).continuousOn
    local_le z _ := Eventually.of_forall fun r => by
      rw [OAI.Analysis.Harmonic.avg_eq_integral]
      simpa using h.hol hl (.const _ (reread A l u (fun _ : X => ())))
        (S := Unit)
        (fun _ => ⟨fun _ => (), fun _ => (), 0, (chord_zero ..).symm⟩)
        (fun v => p (z + r * v))
        (fun x _ _ => (hp x _).comp (by fun_prop)) sw
  }

variable {N : ℕ} [NeZero N] [Alphabet (ZMod N)]

lemma echo [Arena.Laws] {l u : ℝ} (hl : l ≤ u) (hN : 1 < N)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hk : (N:ℝ)^2 ≤ k)
    {C : ℝ}
    (small : ∀ w : ZMod N × ZMod N → ℂ, EvenList w → (∀ q, ‖w q‖ ≤ 2) →
      m.fee u (A.anchor (ZMod N) l) (tone (fun x => s * digit x) w) ≤ C) :
    (u-l) * √(Real.log N) ≤
      2 * (C + 32 * ((N:ℝ)^2 / k) * (3 - Real.log s)) := by
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hk' : 0 < k := lt_of_lt_of_le (by positivity) hk
  have k₀ : (k:ℂ) ≠ 0 := by exact_mod_cast hk'.ne'
  have n₀ : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have sig := h.test_defect hk' hl (lower_anchor A l) (@id (ZMod N))
  change D .. ≤ _ at sig
  have w : width (ZMod N) = Real.log N := by simp [width, Nat.card_eq_fintype_card]
  have pos := Real.log_pos hN'
  rw [D_anchor, w, max_eq_left (by linarith), Function.comp_id] at sig
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.2 pos)
  rw [mul_comm (u-l), ← mul_assoc, Real.mul_self_sqrt pos.le]
  apply sig.trans
  gcongr
  let c : ℝ := (N:ℝ)^2 / k
  have hc : 0 < c := by unfold c; positivity
  have c1 := (div_le_one hk').mpr hk

  let p (z : ℂ) (x : ZMod N) := c * z * digit x
  have Ps := h.psh hl (even_wave N 1) p (by intros; unfold p; fun_prop)
  let τ : ℂ := (2 * Real.pi / N) * Complex.I
  have sig₀ : tone digit (whistle k N) = tone (p τ) (wave N 1) := by
    ext x q
    simp only [tone, wave, whistle, spike, p, τ, c]
    push_cast
    field_simp
  rw [sig₀]
  refine (DigitPhase.corona Ps ?_ (b := 8 * c) (by positivity) ?_ (D := C) (half_pos hs)
    (by gcongr) ?_ τ (by simp [τ])).trans ?_
  · intro z w per
    apply h.periodic
    intro x q
    rw [Complex.exp_eq_exp_iff_exists_int] at per ⊢
    obtain ⟨i,rfl⟩ := per
    refine ⟨i * x.val * (q.1.val - (q.2.val:ℤ)), ?_⟩
    simp only [tone, p, wave, digit, c]
    push_cast
    field_simp
  · refine ⟨2 * dist (A.anchor (ZMod N) l) (A.anchor _ u),
      fun z => (h.lip _ _ (A.anchor _ u) _).trans ?_⟩
    rw [add_comm]
    refine add_le_add le_rfl ?_
    rw [show 8 * c * ‖z‖ = 4 * ((c * ‖z‖) * 2) by ring]
    apply h.lower (lower_anchor A u) (by positivity) (even_wave N 1)
    intro x q
    rw [tone, norm_mul]
    refine mul_le_mul ?_ (by simpa using norm_wave 1 q) (norm_nonneg _) (by positivity)
    simp only [p, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact mul_le_of_le_one_right (by positivity) (norm_digit _)

  · intro z hz
    have e : tone (p z) (wave N 1) = tone (fun x => s * digit x) (wave N (c*z/s)) := by
      have : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      ext x q
      simp only [tone, wave, p]
      field_simp
    rw [e]
    apply small _ (even_wave ..)
    intro q
    refine (norm_wave _ q).trans (mul_le_of_le_one_right (by norm_num) ?_)
    rw [norm_div, norm_mul]
    simp only [Complex.norm_real, Real.norm_of_nonneg hc.le, Real.norm_of_nonneg hs.le]
    exact (div_le_one hs).mpr ((mul_le_of_le_one_left (norm_nonneg z) c1).trans (by linarith))
  · rw [Real.log_div hs.ne' (by norm_num), ← mul_assoc 4 8, show (4:ℝ)*8 = 32 by norm_num]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])
      (mul_nonneg (by norm_num) hc.le))

end Meter.Laws
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
