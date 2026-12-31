module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare.Setting.Return
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare.TestHaar

/-!
# Realizing correlations

Abstract periodization argument for the Steinberg globalization (Papers 6 & 8).
Transfers correlations of a local test function on any fixed compact set of
translations. In the application, a character symmetry (which is preserved)
will force cuspidality.

Rather than unfold and compare normalizations of quotient Haar, we apply to test
functions on H the positive linear functional of extending, periodizing, and
taking global average. By translation invariance it is proportional to Haar on H.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare

open MeasureTheory
open scoped ComplexConjugate

variable {Γ G H L : Type} [Group Γ] [Group G] [TopologicalSpace G]

structure Automorphic (rat : Γ →* G) (f : G → ℂ) : Prop where
  cont : Continuous f
  bound : ∃ C, ∀ x, ‖f x‖ ≤ C
  left (i x) : f (rat i * x) = f x

/-- Average over the automorphic quotient. -/
structure Mean (rat : Γ →* G) (M : (G → ℂ) → ℂ) : Prop where
  add {f g} : Automorphic rat f → Automorphic rat g → M (f + g) = M f + M g
  smul {f} : Automorphic rat f → ∀ c : ℂ, M (c • f) = c * M f
  mono {f g} : Automorphic rat f → Automorphic rat g →
    (∀ x, (f x).re ≤ (g x).re) → (M f).re ≤ (M g).re
  pos {f} : Automorphic rat f → (∀ x, 0 ≤ (f x).re) → 0 < (f 1).re → 0 < (M f).re
  right {f} : Automorphic rat f → ∀ a, M (fun x ↦ f (x * a)) = M f

variable [Group H] [TopologicalSpace H] [Group L] [TopologicalSpace L]

namespace Setting

variable (S : Setting Γ G H L)

/-- Transfer of local test. -/
def theta (b : G → ℝ) (f : H → ℂ) : G → ℂ :=
  period S.rat (S.lift b f)

variable {b : G → ℝ} {f g : H → ℂ}

lemma theta_smul (c : ℂ) : S.theta b (c • f) = c • S.theta b f := by
  have : S.lift b (c • f) = c • S.lift b f :=
    funext fun x ↦ mul_left_comm _ c _
  rw [theta, this, period_smul, theta]

lemma theta_right (a) :
    S.theta b (fun y ↦ f (y * a)) = fun x ↦ S.theta b f (x * S.inc a) :=
  funext fun x ↦ tsum_congr fun i ↦ by rw [← mul_assoc, S.lift_inc]

lemma theta_character {a} {c : ℂ} (h : ∀ y, f (y * a) = c * f y) (x) :
    S.theta b f (x * S.inc a) = c * S.theta b f x := by
  change (fun z ↦ S.theta b f (z * S.inc a)) x = _
  rw [← theta_right, show (fun y ↦ f (y * a)) = c • f from funext h, theta_smul]
  rfl

lemma theta_diag (a)
    (h : ∀ x, S.lift b f x ≠ 0 →
      ∀ i, S.lift b f (S.rat i * x * S.inc a) ≠ 0 → i = 1)
    (x) :
    conj (S.theta b f x) * S.theta b f (x * S.inc a) =
      S.theta (b * b) (fun y ↦ conj (f y) * f (y * a)) x := by
  rw [theta, period, Complex.conj_tsum, ← tsum_mul_right]
  refine tsum_congr fun i ↦ ?_
  have diag : conj (S.lift b f (S.rat i * x)) * S.lift b f (S.rat i * x * S.inc a) =
      S.lift (b * b) (fun y ↦ conj (f y) * f (y * a)) (S.rat i * x) := by
    rw [S.lift_inc]
    simp only [lift, map_mul, Complex.conj_ofReal, Pi.mul_apply, Complex.ofReal_mul]
    exact mul_mul_mul_comm ..
  rw [← diag]
  by_cases hn : S.lift b f (S.rat i * x) = 0
  · rw [hn, map_zero, zero_mul, zero_mul]
  · change _ * period S.rat (S.lift b f) (x * S.inc a) = _
    rw [← period_left S.rat _ i (x * S.inc a), ← mul_assoc,
      period, tsum_eq_single 1, map_one, one_mul]
    intro j hj
    rw [← mul_assoc]
    exact not_ne_iff.mp (fun e ↦ hj (h _ hn j e))

variable [IsTopologicalGroup G]

lemma theta_add (hb : HasCompactSupport b)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    S.theta b (f + g) = S.theta b f + S.theta b g := by
  have : S.lift b (f + g) = S.lift b f + S.lift b g := funext fun _ ↦ mul_add _ _ _
  rw [theta, this]
  exact period_add (S.lift_locFinite hb hf) (S.lift_locFinite hb hg)

lemma sum_re {I : Type} {a : I → ℂ} (h : Summable a) :
    Summable (fun i ↦ (a i).re) := Complex.reCLM.summable h

lemma theta_mono (hb : HasCompactSupport b) (hb0 : ∀ x, 0 ≤ b x)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (h : ∀ y, (f y).re ≤ (g y).re) (x) :
    (S.theta b f x).re ≤ (S.theta b g x).re := by
  have h1 := (S.lift_locFinite hb hf).summable x
  have h2 := (S.lift_locFinite hb hg).summable x
  rw [theta, theta, period, period, Complex.re_tsum h1, Complex.re_tsum h2]
  refine (sum_re h1).tsum_le_tsum (fun i ↦ ?_) (sum_re h2)
  rw [lift, lift, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (h _) (hb0 _)

lemma theta_sum_ge (hb : HasCompactSupport b) (hb0 : ∀ x, 0 ≤ b x)
    (hf : HasCompactSupport f) (h : ∀ y, 0 ≤ (f y).re) (x) :
    b (S.rest x) * (f (S.pr x)).re ≤ (S.theta b f x).re := by
  have h1 := (S.lift_locFinite hb hf).summable x
  rw [theta, period, Complex.re_tsum h1]
  refine le_trans ?_ ((sum_re h1).le_tsum 1 ?_)
  · rw [map_one, one_mul, lift, Complex.re_ofReal_mul]
  · intro i _
    rw [lift, Complex.re_ofReal_mul]
    exact mul_nonneg (hb0 _) (h _)

variable [LocallyCompactSpace G]

lemma theta_auto (hb : Continuous b) (hb' : HasCompactSupport b)
    (hf : Continuous f) (hf' : HasCompactSupport f) :
    Automorphic S.rat (S.theta b f) := by
  have hc := period_continuous (S.lift_continuous hb hf) (S.lift_locFinite hb' hf')
  exact ⟨hc, period_bdd hc (S.lift_mod hb' hf') (period_left _ _)
    (fun _ x ↦ by rw [one_mul]), period_left _ _⟩

open Measure

variable [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  [T2Space H] [LocallyCompactSpace H]
  (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {M : (G → ℂ) → ℂ}

lemma theta_mean (hM : Mean S.rat M) (hb : Continuous b) (hb' : HasCompactSupport b)
    (hb0 : ∀ x, 0 ≤ b x) (hb1 : b 1 = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ f, Continuous f → HasCompactSupport f →
      M (S.theta b f) = c * ∫ x, f x ∂μ := by
  apply RightIntegral.unique (L := fun f ↦ M (S.theta b f))
  constructor
  · intro f g hf hf' hg hg'
    rw [S.theta_add hb' hf' hg']
    exact hM.add (S.theta_auto hb hb' hf hf') (S.theta_auto hb hb' hg hg')
  · intro f hf hf' c
    rw [S.theta_smul]
    exact hM.smul (S.theta_auto hb hb' hf hf') c
  · intro f g hf hf' hg hg' h
    exact hM.mono (S.theta_auto hb hb' hf hf') (S.theta_auto hb hb' hg hg')
      (S.theta_mono hb' hb0 hf' hg' h)
  · intro f hf hf' h hpos
    have hle := S.theta_sum_ge hb' hb0 hf' h
    apply hM.pos (S.theta_auto hb hb' hf hf')
    · exact fun x ↦ (mul_nonneg (hb0 _) (h _)).trans (hle x)
    · apply lt_of_lt_of_le _ (hle 1)
      rwa [S.rest_one, hb1, map_one, one_mul]
  · intro f hf hf' a
    rw [S.theta_right]
    exact hM.right (S.theta_auto hb hb' hf hf') _

/-- Transfer a correlation function on a prescribed compact set, while preserving
any character type on the right. -/
theorem realize [IsTopologicalGroup L] [T2Space L]
    (hM : Mean S.rat M) (hf : Continuous f) (hf' : HasCompactSupport f)
    {K : Set H} (hK : IsCompact K) :
    ∃ g : G → ℂ, Automorphic S.rat g ∧
      (∀ a c, (∀ y, f (y * a) = c * f y) → ∀ x, g (x * S.inc a) = c * g x) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ a ∈ K, M (fun x ↦ conj (g x) * g (x * S.inc a)) =
        r * ∫ y, conj (f y) * f (y * a) ∂μ := by
  obtain ⟨b, hb, hb', hb1, hs⟩ := S.separate hf' hK
  obtain ⟨r, hr, hm⟩ := S.theta_mean μ hM (hb.mul hb) hb'.mul_right
    (fun x ↦ mul_self_nonneg (b x)) (by rw [Pi.mul_apply, hb1, mul_one])
  refine ⟨S.theta b f, S.theta_auto hb hb' hf hf', fun _ _ ↦ S.theta_character,
    r, hr, fun a ha ↦ ?_⟩
  rw [funext (S.theta_diag a (hs a ha))]
  exact hm _ ((Complex.continuous_conj.comp hf).mul
    (hf.comp (continuous_id'.mul continuous_const)))
    ((hf'.comp_left (map_zero (starRingEnd ℂ))).mul_right)

end Setting

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare
