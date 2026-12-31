module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ClipBounds
public import OAI.NumberTheory.Langlands.WaveSpectrum
public import OAI.NumberTheory.Langlands.LProfile.Coord
public import OAI.NumberTheory.Langlands.FourierConj
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraSample
import OAI.NumberTheory.Langlands.FundamentalCurve.Window

/-!
# The exact wave cone

Signal side: exponential decay, clipped Fourier bounds, support condition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Real
open scoped ComplexConjugate
open _root_.MeasureTheory TimeGroup Filter Topology
open scoped NNReal Analysis.Langlands.Frobenius

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

namespace LProfile

/-- Complexified signal. -/
def csig (P : LProfile G) (z : TimeGroup G) : ℂ := P.signal z

lemma integrable_csig (P : LProfile G) : Integrable P.csig (kappa G) :=
  P.integrable_signal.ofReal

lemma csig_conj (P : LProfile G) : (fun z => conj (P.csig z)) = P.csig :=
  funext fun _ => Complex.conj_ofReal _

end LProfile

namespace FundamentalCurve

/-- Sample at a mode. -/
def atMode (F : TimeGroup G → ℂ) (p : TimeMode G) : p.Mat :=
  sample F p.1 p.2

variable {F H : TimeGroup G → ℂ} (p : TimeMode G)

theorem atMode_smul (c : ℂ) : atMode (c • F) p = c • atMode F p :=
  sample_smul ..

theorem atMode_add (h : Integrable F (kappa G)) (h' : Integrable H (kappa G)) :
    atMode (F + H) p = atMode F p + atMode H p :=
  sample_add h h' ..

theorem atMode_csig (P : LProfile G) :
    atMode P.csig p = star (P.coord p) := by
  rw [atMode, sample_eq_integral P.integrable_csig, LProfile.coord]
  refine Eq.trans ?_ ((starL' ℝ).toContinuousLinearMap.integral_comp_comm
    (P.integrable_smul_S p))
  apply integral_congr_ae
  filter_upwards with z
  change ((P.signal z : ℝ) : ℂ) • p.ρ z⁻¹ = star (P z • p.S z)
  rw [Complex.coe_smul, LProfile.signal, p.S_apply, star_smul, star_smul, star_trivial,
    star_trivial, p.ρ_inv, smul_smul, mul_comm]

lemma integrable_conjugate (h : Integrable F (kappa G)) :
    Integrable (fun z => conj (F z)) (kappa G) :=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp h

theorem conjPair_atMode (q : TimeMode G) (h : Integrable F (kappa G)) :
    p.urep.ConjPair q.urep (atMode F p) (atMode (fun z => conj (F z)) q) := by
  have h' : Integrable (fun z => conj (F z)) (kappa G) := integrable_conjugate h
  rw [atMode, atMode, sample_eq_fourier h, sample_eq_fourier h']
  exact p.urep.conjPair_fourier q.urep h

theorem norm_atMode_conj (h : Integrable F (kappa G)) :
    ‖atMode (fun z => conj (F z)) p‖ = ‖atMode F p.dual‖ :=
  (conjPair_atMode p.dual p h).symm.norm p.conj_char

lemma ClipBounds.conjugate (h : ClipBounds F) : ClipBounds (fun z => conj (F z)) := by
  let d := (show Function.Involutive (UDual.dual (G := G)) from UDual.dual_dual).toPerm
  apply h.transfer (integrable_conjugate h.int) d 1 zero_le_one
  intro a b ρ t
  refine ⟨a, b, -t, abs_neg _, ?_⟩
  have he : clip a b (fun z => conj (F z)) = fun z => conj (clip a b F z) := by
    funext z; simp only [clip]; split <;> simp
  rw [he, one_mul]
  exact (norm_atMode_conj (ρ, t) (integrable_clip h.int a b)).le

variable (M : UDual G → Measure ℝ)

/-- Signal criterion. -/
structure PureSignal (p : TimeMode G) (F : TimeGroup G → ℂ) : Prop where
  continuous : Continuous F
  clip : ClipBounds F
  vanishes (r : TimeMode G) : r ≠ p → r ≠ p.dual → 0 < r.cost M → atMode F r = 0
  fast : ∃ a > (1 : ℝ), ∃ C > (0 : ℝ), ∀ z, ‖F z‖ ≤ C * exp (-a * |z.1.toAdd|)

/-- Wave criterion. -/
def PureWave (p : TimeMode G) (P : LProfile G) : Prop :=
  PureSignal M p P.csig

namespace PureSignal

open MeasureTheory.Langlands Langlands

lemma zero : PureSignal M p 0 where
  continuous := continuous_const
  clip := .zero
  vanishes := by intros; simp [atMode]
  fast := ⟨2, by norm_num, 1, zero_lt_one, fun z => by simp; positivity⟩

variable {M p}

lemma int (h : PureSignal M p F) : Integrable F (kappa G) := h.clip.int

lemma smul (h : PureSignal M p F) (c : ℂ) : PureSignal M p (c • F) where
  continuous := continuous_const.smul h.continuous
  clip := h.clip.smul _
  vanishes _ n d pos := by rw [atMode_smul, h.vanishes _ n d pos, smul_zero]
  fast := by
    obtain ⟨a, ha, C, hC, hz⟩ := h.fast
    refine ⟨a, ha, (‖c‖+1) * C, by positivity, fun z => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul (by linarith) (hz _) (norm_nonneg _) (by positivity)

lemma add (h : PureSignal M p F) (g : PureSignal M p H) : PureSignal M p (F + H) where
  continuous := h.continuous.add g.continuous
  clip := h.clip.add g.clip
  vanishes _ n d pos := by
    rw [atMode_add _ h.int g.int, h.vanishes _ n d pos, g.vanishes _ n d pos, zero_add]
  fast := by
    obtain ⟨a, ha, C, hC, hz⟩ := h.fast
    obtain ⟨b, hb, D, hD, hz'⟩ := g.fast
    refine ⟨min a b, lt_min ha hb, C + D, by positivity, fun z => ?_⟩
    rw [add_mul]
    apply le_trans ((norm_add_le ..).trans (add_le_add (hz z) (hz' z)))
    gcongr
    · exact min_le_left ..
    · exact min_le_right ..

lemma conjugate (h : PureSignal M p F) (hs : WaveSpectrum M) :
    PureSignal M p (fun z => conj (F z)) where
  continuous := Complex.continuous_conj.comp h.continuous
  clip := h.clip.conjugate
  vanishes r n d pos := by
    apply norm_eq_zero.mp
    rw [norm_atMode_conj _ h.int, h.vanishes, norm_zero]
    · simpa only [Ne, TimeMode.dual_eq_iff] using d
    · simpa using n
    · rwa [hs.cost_dual]
  fast := by simpa using h.fast

lemma adjoint (h : PureSignal M p F) :
    PureSignal M p (fun z => conj (F z⁻¹)) where
  continuous := Complex.continuous_conj.comp (h.continuous.comp continuous_inv)
  clip := h.clip.conj_inv
  vanishes r n d pos := by
    rw [atMode, sample_conj_inv h.int]
    change star (atMode F r) = 0
    rw [h.vanishes r n d pos, star_zero]
  fast := by
    obtain ⟨a, ha, C, hC, hz⟩ := h.fast
    exact ⟨a, ha, C, hC, fun z => by simpa using hz z⁻¹⟩

lemma mul_right (h : PureSignal M p F) (y : TimeGroup G) :
    PureSignal M p (fun z => F (z * y)) where
  continuous := h.continuous.comp (continuous_id.mul continuous_const)
  clip := h.clip.mul_right _
  vanishes r n d pos := by
    rw [atMode, sample_mul_right h.int]
    change r.ρ y * atMode F r = 0
    rw [h.vanishes r n d pos, mul_zero]
  fast := by
    obtain ⟨a, ha, C, hC, hz⟩ := h.fast
    refine ⟨a, ha, C * exp (a * |y.1.toAdd|), by positivity, fun z => ?_⟩
    apply (hz _).trans
    rw [mul_assoc, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [exp_le_exp, neg_mul, neg_mul, ← sub_eq_add_neg, ← mul_sub, ← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    change -|z.1.toAdd + y.1.toAdd| ≤ _
    have h := abs_sub_le z.1.toAdd (-y.1.toAdd) 0
    simp only [sub_zero, sub_neg_eq_add, abs_neg] at h
    linarith

lemma exists_profile (h : PureSignal M p F)
    (hn : ∀ z, F z = (‖F z‖ : ℂ)) :
    ∃ P : LProfile G, PureWave M p P ∧ P.csig = F := by
  obtain ⟨a, ha, C, hC, hb⟩ := h.fast
  let v (z : TimeGroup G) := exp (-(z.1.toAdd / 2)) * ‖F z‖
  let w (z : TimeGroup G) := exp z.1.toAdd * v z
  have vc : Continuous v :=
    ((continuous_fst.toAdd.div_const _).neg.rexp).mul h.continuous.norm
  have wc : Continuous w := continuous_fst.toAdd.rexp.mul vc
  let B (z : TimeGroup G) := C * exp (-(1/2) * |z.1.toAdd|)
  have bound (z) (t) (ht : t ≤ |z.1.toAdd| / 2) :
      exp t * ‖F z‖ ≤ B z := by
    apply (mul_le_mul_of_nonneg_left (hb z) (exp_pos t).le).trans
    rw [mul_left_comm, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      nlinarith [abs_nonneg z.1.toAdd])) hC.le
  have vb (z) : v z ≤ B z :=
    bound _ _ (by linarith [neg_le_abs z.1.toAdd])
  have wb (z) : w z ≤ B z := by
    unfold w v
    rw [← mul_assoc, ← exp_add]
    exact bound _ _ (by linarith [le_abs_self z.1.toAdd])
  have bb (z) : B z ≤ C := mul_le_of_le_one_right hC.le (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _)))
  have bi : Integrable B (kappa G) := by
    have hf : MeasurePreserving (fun z : TimeGroup G => z.1.toAdd) (kappa G) volume :=
      measurePreserving_fst (ν := haarProb G)
    have hi := integrable_exp_neg_abs (by norm_num : (0:ℝ) < 1/2)
    exact ((hf.integrable_comp hi.aestronglyMeasurable).mpr hi).const_mul C
  have vn (z) : 0 ≤ v z := by unfold v; positivity
  let P : LProfile G := {
    toFun := v
    nonneg := vn
    lower := vc.lowerSemicontinuous
    bounded := ⟨C, fun z => (vb z).trans (bb z)⟩
    bounded_weight := ⟨C, fun z => (wb z).trans (bb z)⟩
    integrable := bi.mono_nonneg vc.aestronglyMeasurable (.of_forall vn) (.of_forall vb)
    integrable_weight := bi.mono_nonneg wc.aestronglyMeasurable
      (.of_forall fun _ => mul_nonneg (exp_pos _).le (vn _)) (.of_forall wb) }
  have he : P.csig = F := by
    funext z
    change ((√(exp z.1.toAdd) * v z : ℝ) : ℂ) = F z
    rw [← exp_half]
    unfold v
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    exact (hn z).symm
  exact ⟨P, show PureSignal M p P.csig from he.symm ▸ h, he⟩

end PureSignal

namespace PureWave

lemma zero : PureWave M p 0 := by
  unfold PureWave
  rw [show (0 : LProfile G).csig = 0 by funext; simp [LProfile.csig]]
  exact PureSignal.zero ..

variable {M p} {P Q : LProfile G}

lemma csig (h : PureWave M p P) : PureSignal M p P.csig := h

lemma continuous (h : PureWave M p P) : Continuous P := by
  have eqn : P.toFun = fun z => (P.csig z).re / √(scale z) := by
    funext z
    rw [eq_div_iff (sqrt_pos.2 (scale_pos z)).ne', mul_comm]
    rfl
  rw [eqn]
  exact (Complex.continuous_re.comp h.csig.continuous).div continuous_scale.sqrt
    (fun z => (sqrt_pos.2 (scale_pos z)).ne')

lemma add (h : PureWave M p P) (g : PureWave M p Q) : PureWave M p (P + Q) := by
  unfold PureWave
  rw [show (P + Q).csig = P.csig + Q.csig by funext; simp [LProfile.csig, LProfile.signal_add]]
  exact h.csig.add g.csig

lemma smul (h : PureWave M p P) (r : ℝ≥0) : PureWave M p (r • P) := by
  unfold PureWave
  rw [show (r • P).csig = (r : ℂ) • P.csig by
    funext; simp [LProfile.csig, LProfile.signal_smul]]
  exact h.csig.smul _

lemma right (h : PureWave M p P) (y) : PureWave M p (P.right y) := by
  unfold PureWave
  rw [show (P.right y).csig = (√(scale y) : ℂ) • fun z => P.csig (z * y⁻¹) by
    funext; simp [LProfile.csig, LProfile.signal_right]]
  exact (h.csig.mul_right _).smul _

lemma rev (h : PureWave M p P) : PureWave M p P.rev := by
  unfold PureWave
  rw [show P.rev.csig = fun z => conj (P.csig z⁻¹) by
    funext; simp [LProfile.csig, LProfile.signal_rev]]
  exact h.csig.adjoint

end PureWave
end FundamentalCurve
end OAI.NumberTheory.Langlands
