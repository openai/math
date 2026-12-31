module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Window
public import OAI.NumberTheory.Langlands.FundamentalCurve.ClipBounds
public import OAI.NumberTheory.Langlands.TimeMode.ModeAlg
public import OAI.NumberTheory.Langlands.FourierDefs
import OAI.NumberTheory.Langlands.UDual.FourierPoly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraSample
import OAI.Analysis.Langlands.FourierBasic

/-!
# Windowed mode polynomial

Basic building block for exact selectors. Samples only occur at the chosen
angular type; their time dependence is the shifted transform of the window.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Analysis.Langlands Langlands

open _root_.MeasureTheory Langlands.TimeGroup Langlands.ArithmeticIntersections Multiplicative
open scoped Frobenius

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Wave seed. -/
def seed (p : TimeMode G) (A : p.Mat) (w : ℝ → ℝ) (z : TimeGroup G) : ℂ :=
  (timeChar (-p.2) z.1 * w z.1.toAdd) * p.1.poly A z.2

variable {w : ℝ → ℝ} (p : TimeMode G) (A : p.Mat)

lemma continuous_seed (hw : Continuous w) : Continuous (seed p A w) :=
  (((timeChar _).continuous.comp continuous_fst).mul
    (Complex.continuous_ofReal.comp (hw.comp continuous_fst.toAdd))).mul
      ((p.1.poly A).continuous.comp continuous_snd)

lemma norm_seed [CompactSpace G] (z : TimeGroup G) :
    ‖seed p A w z‖ ≤ |w z.1.toAdd| * ‖p.1.poly A‖ := by
  rw [seed, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_timeChar, one_mul]
  exact mul_le_mul_of_nonneg_left ((p.1.poly A).norm_coe_le_norm _) (abs_nonneg _)

private lemma int_time {t : ℝ} (hw : Integrable w) :
    Integrable (fun x => timeChar t (ofAdd x) * w x) := by
  exact (show Integrable (fun x => (w x : ℂ)) from hw.ofReal).bdd_smul 1
    ((timeChar _).continuous.comp continuous_id'.ofAdd).aestronglyMeasurable
    (ae_of_all _ fun _ => (norm_timeChar ..).le)

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

lemma integrable_seed (hw : Integrable w) : Integrable (seed p A w) (kappa G) :=
  (show Integrable (fun x : Multiplicative ℝ => timeChar (-p.2) x * w x.toAdd) volume from
    int_time (t := -p.2) hw).mul_prod (integrable_haarProb_continuous (p.1.poly A).continuous)

lemma sample_seed (hw : Integrable w) (ρ : UDual G) (t : ℝ) :
    sample (seed p A w) ρ t = angFT (fun x => (w x : ℂ)) (t - p.2) • ρ.fourier (p.1.poly A) :=
  (sample_sep (int_time (t := -p.2) hw)
    (integrable_haarProb_continuous (p.1.poly A).continuous) ρ t).trans
    (congrArg (· • _) (angFT_exp_smul _ _ _))

lemma sample_seed_ne (hw : Integrable w) {ρ : UDual G} (hne : ρ ≠ p.1) (t : ℝ) :
    sample (seed p A w) ρ t = 0 := by
  rw [sample_seed p A hw, UDual.fourier_poly_ne _ hne, smul_zero]

lemma sample_seed_eq {a : ℝ} (hw : IsWindow a w) :
    sample (seed p A w) p.1 p.2 = A := by
  rw [sample_seed p A hw.integrable, UDual.fourier_poly, sub_self]
  simp [angFT, laplace, integral_complex_ofReal, hw.integral]

open Set Real

lemma clipBounds_seed {a : ℝ} (ha : 0 ≤ a) (hw : IsWindow a w) :
    ClipBounds (seed p A w) := by
  let v (c d : ℝ) := (Ioo (c - d) (c + d)).indicator w
  have eqn (c d) : clip c d (seed p A w) = seed p A (v c d) := by
    funext z
    have he : |z.1.toAdd - c| < d ↔ c - d < z.1.toAdd ∧ z.1.toAdd < c + d := by
      rw [abs_lt]; constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
    simp only [clip, seed, he, v, indicator, mem_Ioo]
    split <;> simp
  have hi (c d) : Integrable (v c d) := hw.integrable.indicator measurableSet_Ioo
  refine ⟨integrable_seed p A hw.integrable, ⟨{p.1}, ?_⟩, ?_⟩
  · intros ρ hρ c d t
    rw [eqn, sample_seed_ne p A (hi ..) (by simpa using hρ)]
  · intro ρ
    refine ⟨(1 + (π * a + π * a)) * (1 + |p.2|) * ‖ρ.fourier (p.1.poly A)‖, ?_⟩
    intro c d t
    rw [eqn, sample_seed p A (hi ..), norm_smul, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hb := abs_add_le (t - p.2) p.2
    rw [sub_add_cancel] at hb
    have hb' : 1 + |t| ≤ (1 + |t - p.2|) * (1 + |p.2|) := by
      nlinarith [mul_nonneg (abs_nonneg (t - p.2)) (abs_nonneg p.2)]
    apply le_trans (mul_le_mul_of_nonneg_left hb' (norm_nonneg _))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw.decay ha _ _ _) (by positivity)

end OAI.NumberTheory.Langlands.FundamentalCurve
