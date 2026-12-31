module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Laws
public import OAI.NumberTheory.Langlands.UDual.CompactCasimir
public import OAI.NumberTheory.Langlands.Comp
import OAI.NumberTheory.Langlands.URep.CylChar
import OAI.NumberTheory.Langlands.UDual.CasimirBasic
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.UnitaryDualUnit
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.FRep.Invariants
import OAI.LieTheory.Langlands.Bump
import OAI.NumberTheory.Langlands.UnitProbe
import OAI.NumberTheory.Langlands.UnitDecay
import OAI.Analysis.Langlands.FourierBasic
import OAI.NumberTheory.Langlands.LieCompact
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Frequency mass bound uniform in compact types

As in P2 fc:flow:angularmass, with simplifications:
* symmetrized spectral majorant eliminates mixed term;
* dominate angular loss pointwise, then use positivity;
* scalar frequency growth bound handles the purely temporal piece.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open Analysis.Langlands LieTheory.Langlands

open TimeGroup _root_.MeasureTheory Set
open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K]

open LieAlg in
variable (G) in
private lemma majorant : ∃ f : G → ℝ, Smooth f ∧ f 1 = 0 ∧
    ∀ (ρ : UDual G) (g : G),
      ρ.dim - (ρ.char g).re ≤ ρ.dim * (1 + ρ.casimir) * f g := by
  obtain ⟨b, hb, -, hs, hi, hb1⟩ := exists_smooth_tsupport_local
    (((isCAt_log (G := G) (n := ω)).eventually (by simp)).and eventually_exp_log)
  have hm : Smooth (fun g ↦ b g * ‖log g‖^2) := by
    apply isC_of_tsupport
    intro g hg
    refine (hb.isCAt g).mul (((hs (tsupport_mul_subset_left hg)).1.of_le le_top).postcomp
      (φ := fun x ↦ ‖x‖^2) ?_)
    exact contDiffAt_id.norm_sq ℝ
  refine ⟨fun g ↦ (1 - b g) * 2 + b g * ‖log g‖^2,
    ((isC_const.sub hb).mul isC_const).add hm, by simp [hb1.eq_of_nhds], fun ρ g ↦ ?_⟩
  dsimp only
  have hd : (0:ℝ) ≤ ρ.dim := Nat.cast_nonneg _
  have h1 := (abs_le.mp (Complex.abs_re_le_norm (ρ.char g))).1
  have h2 : ‖ρ.char g‖ ≤ ρ.dim := ρ.urep.norm_char_le _
  have nn := mul_nonneg hd ρ.casimir_nonneg
  have hu : ρ.dim - (ρ.char g).re ≤ ρ.dim * (1 + ρ.casimir) * 2 := by
    linarith only [h1,h2,nn]
  by_cases hz : b g = 0
  · rw [hz, sub_zero, one_mul, zero_mul, add_zero]; exact hu
  have hv : ρ.dim - (ρ.char g).re ≤ ρ.dim * (1 + ρ.casimir) * ‖log g‖^2 := by
    have hl := ρ.sub_re_char_exp_le (log g)
    rw [(hs (subset_tsupport b hz)).2] at hl
    linarith only [hl, mul_nonneg nn (sq_nonneg ‖log g‖), mul_nonneg hd (sq_nonneg ‖log g‖)]
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (hi g).2),
    mul_le_mul_of_nonneg_left hv (hi g).1]

variable [MeasurableSpace K] [Wave K] [Laws K]

private def test (h : ℝ → ℂ) (σ : UDual K) (z : TimeGroup K) : ℂ :=
  h z.1.toAdd * σ.char z.2

private lemma lower (σ : UDual K) {h : ℝ → ℂ} (hd : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (hr : ∀ x, (h x).im = 0)
    {B : TimeGroup K → ℂ} (hB : CylTest B) (h1 : B 1 = 0) (c : ℝ)
    (hb : ∀ z, ‖h z.1.toAdd‖ * (σ.dim - (σ.char z.2).re) ≤ c * (B z).re) :
    σ.dim * (L K (test h 1)).re ≤ (L K (test h σ)).re + c * (L K B).re := by
  let f := test h σ + (c : ℂ) • B + (-(σ.dim : ℂ)) • test h 1
  have ht (τ : UDual K) : CylTest (test h τ) :=
    (cylTest_of_time hd hc).mul_right τ.urep.cylSmooth_char_snd
  have he z : (f z).re =
      c * (B z).re - (h z.1.toAdd).re * (σ.dim - (σ.char z.2).re) := by
    simp [f, test, hr]; ring
  have hf : 0 ≤ (L K f).re := by
    apply Laws.nonneg (((ht σ).add (hB.const_smul _)).add ((ht 1).const_smul _))
    · intro z
      rw [he]
      refine sub_nonneg.mpr (le_trans ?_ (hb z))
      exact mul_le_mul_of_nonneg_right (Complex.re_le_norm _)
        (sub_nonneg.mpr ((Complex.re_le_norm _).trans (σ.urep.norm_char_le _)))
    · rw [he, h1, Prod.snd_one, show σ.char 1 = σ.dim from σ.urep.char_one]
      simp
  unfold f at hf
  rw [Laws.basic.add ((ht σ).add (hB.const_smul _)) ((ht 1).const_smul _),
      Laws.basic.add (ht σ) (hB.const_smul _), Laws.basic.smul _ hB, Laws.basic.smul _ (ht 1)] at hf
  simp at hf
  linarith only [hf]

omit [IsTopologicalGroup K] [CompactSpace K] in
private lemma spectral_error (b : ℝ → ℝ) (bd : Continuous b) (bc : HasCompactSupport b) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (σ : UDual K) {h : ℝ → ℂ}, ContDiff ℝ ∞ h → HasCompactSupport h →
      (∀ x, ‖h x‖ ≤ b x) →
      |(L K (test h σ)).re + (∫ t, angFT h t ∂freq σ).re| ≤ σ.dim * P := by
  let c (s : ℂ) := ∫ x, Real.exp (s.re * x) * b x
  refine ⟨|c (1/2)| + |c (-1/2)|, by positivity, fun σ h hd hc hb ↦ ?_⟩
  have hu (s : ℂ) : ‖laplace h s‖ ≤ |c s| := by
    refine (norm_laplace_le _ _).trans (le_trans ?_ (le_abs_self _))
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (((continuous_const.mul continuous_id').rexp.mul bd).integrable_of_hasCompactSupport
        bc.mul_left)
      (Filter.Eventually.of_forall fun x ↦ mul_le_mul_of_nonneg_left (hb x) (by positivity))
  unfold test
  rw [Laws.spectral.formula _ hd hc, Complex.sub_re, sub_add_cancel]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_natCast]
  refine mul_le_mul ?_ ((norm_add_le ..).trans (add_le_add (hu _) (hu _)))
    (norm_nonneg _) (Nat.cast_nonneg _)
  rw [Nat.cast_le, FRep.homDim_one]
  exact σ.rep.ρ.invariants.finrank_le.trans σ.urep.dim_rep.le

private lemma combine_bounds {d l w P C B Z S S₁ I I₁ : ℝ}
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hw : 0 ≤ w)
    (hP : 0 ≤ P) (hC : 0 ≤ C)
    (e : d*S₁ ≤ S + d*(1+l)*B)
    (r : |S + I| ≤ d*P) (r₁ : |S₁ + I₁| ≤ P)
    (h : Z ≤ I) (h₁ : I₁ ≤ C*w) :
    Z ≤ (2*P + C + |B|)*d*(1+l+w) := by
  have hu : Z ≤ d * (2*P + C*w + (1+l)*|B|) := by
    linarith only [e, h, (abs_le.mp r).2,
      mul_le_mul_of_nonneg_left (abs_le.mp r₁).1 hd,
      mul_le_mul_of_nonneg_left h₁ hd,
      mul_le_mul_of_nonneg_left (le_abs_self B) (mul_nonneg hd (add_nonneg zero_le_one hl))]
  rw [mul_comm _ d, mul_assoc]
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ hd)
  linarith only [mul_nonneg hP (add_nonneg hl hw), hC, mul_nonneg hC hl,
    mul_nonneg (abs_nonneg B) hw]

/-- Unit frequency mass estimate, uniform on any Lie quotient. -/
public theorem angular_mass_proj (π : K →ₜ* G) (hs : Function.Surjective π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : UDual G) (T : ℝ),
      (freq (ρ.comp π hs)).real (Icc (T-1) (T+1)) ≤
        C * ρ.dim * (1 + ρ.casimir + Real.log (2+|T|)) := by
  obtain ⟨f, hf, h1, hg⟩ := majorant G
  obtain ⟨b, bd, bc, C, hC, probe⟩ :=
    exists_unit_probe _ (Laws.spectral.bound (1 : UDual K))
  obtain ⟨P, hP, hp⟩ := spectral_error (K := K) _ bd.continuous bc
  let B : TimeGroup K → ℂ := fun z ↦ ↑(b z.1.toAdd * f (π z.2))
  have hB : CylTest B :=
    ((cylTest_of_time bd bc).mul_right
      (cylSmooth_comp_hom hf (π.comp (ContinuousMonoidHom.snd _ _)))).clm Complex.ofRealCLM
  refine ⟨2*P + C + |(L K B).re|, by positivity, fun ρ T ↦ ?_⟩
  obtain ⟨h, hd, hc, hr, hb, hu, hl⟩ := probe T
  let σ := ρ.comp π hs
  have he : σ.dim = ρ.dim := ρ.dim_comp π hs
  have g := lower σ hd hc hr hB (by simp [B, h1]) (ρ.dim * (1+ρ.casimir)) (by
    intro z
    have hn := sub_nonneg.mpr ((Complex.re_le_norm _).trans (σ.urep.norm_char_le z.2))
    refine (mul_le_mul_of_nonneg_right (hb _) hn).trans ?_
    change _ * (σ.dim - (σ.char z.2).re) ≤ _ * (↑(b _ * f _) : ℂ).re
    rw [he, show σ.char z.2 = _ from ρ.char_comp π hs _, Complex.ofReal_re,
      mul_left_comm (ρ.dim * _ : ℝ)]
    exact mul_le_mul_of_nonneg_left (hg _ _) ((norm_nonneg _).trans (hb _)))
  have r := hp σ hd hc hb
  have r₁ := hp 1 hd hc hb
  rw [UDual.dim_one, Nat.cast_one, one_mul] at r₁
  rw [he] at r g
  exact combine_bounds (Nat.cast_nonneg _) ρ.casimir_nonneg
    (log_two_add_abs_pos _).le hP hC g r r₁ (hl _ (Laws.spectral.bound σ))
      ((Complex.re_le_norm _).trans hu)

variable (G) [MeasurableSpace G] [Wave G] [Laws G]

/-- Lemma fc:flow:angularmass. Real mass notation (finite by `Laws.spectral.bound`). -/
public theorem angular_mass :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : UDual G) (T : ℝ),
      (freq ρ).real (Icc (T-1) (T+1)) ≤
        C * ρ.dim * (1 + ρ.casimir + Real.log (2+|T|)) := by
  obtain ⟨C, hC, h⟩ := angular_mass_proj (.id G) Function.surjective_id
  refine ⟨C, hC, fun ρ T ↦ ?_⟩
  have he : ρ.comp (.id G) Function.surjective_id = ρ := UDual.ext ρ.val.comp_id
  simpa only [he] using h ρ T

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
