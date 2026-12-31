module

public import OAI.NumberTheory.Langlands.Price.MassDef
public import OAI.NumberTheory.Langlands.IsCharge
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.NumberTheory.Langlands.CutError
import OAI.NumberTheory.Langlands.Price.Tangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The deficit controls cut interchange (one-step version)

Vertical descent cuts estimate and the filtered prefix estimate:
heart error, bisector and low strip; integration with real-part
cancellation.
-/

namespace OAI.NumberTheory.Langlands.Price

open MeasureTheory Filter
open scoped Real

variable {C : TriCat.{0}} (P : Price C) {A X B : C} {p δ : ℝ}

section Strip

private theorem bisector (l : δ ≤ 1/2) (d : 0 ≤ δ)
    (h : P.Ioc p (p+δ) X) :
    P.mass X ≤ (3/2) * turnRe (p+δ/2) (P.Z X) := by
  have h' : P.Icc ((p+δ/2) - δ/2) ((p+δ/2) + δ/2) X := by
    rw [show p + δ / 2 + δ / 2 = p+δ by ring, add_sub_cancel_right]
    exact ⟨P.high_ge h.1, h.2⟩
  have hcos : (2:ℝ)/3 ≤ Real.cos (π*(δ/2)) := by
    apply le_trans _ (cos_pi_mul_le (y := 1/4) (by rw [abs_of_nonneg (by positivity)]; linarith)
      (by norm_num))
    rw [show π * (1/4) = π/4 by ring, Real.cos_pi_div_four]
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have := (mul_le_mul_of_nonneg_right hcos (P.mass_nonneg _)).trans
    (P.cos_mul_mass_le (by linarith) h')
  linarith

open CategoryTheory in
private theorem strip (l : δ ≤ 1/2) (d : 0 ≤ δ)
    (t : C.ext A X B) (ha : P.High p A) (hb : P.High p B) :
    P.mass (P.lower (p+δ) B) ≤ (3/2)*P.mass (P.lower (p+δ) X) := by
  let q := p+δ
  obtain ⟨_, g, tg⟩ := t
  obtain ⟨_, _, tj⟩ := C.fiber (g ≫ P.proj q B)
  have h := tg.coct_ext (P.cut_tri q B) tj
  obtain ⟨K, _, tk⟩ := C.fiber (P.lowerMap q g)
  rw [← P.proj_lowerMap] at tj
  have hk : P.Ioc p q K := by
    refine ⟨?_, P.low_left tk.ext (P.lower_low q X) (P.lower_low q B) (by linarith)⟩
    have hm := P.high_mono (P.upper_high q B) (show p ≤ q by dsimp [q]; linarith)
    exact P.high_right ((P.cut_tri q X).coct_ext tk tj)
      (P.high_ext h ha hm) (P.upper_high ..) (by dsimp [q]; linarith)
  have hl : P.Ioc p q (P.lower q B) :=
    ⟨(P.cut q B).high_B hb, P.lower_low ..⟩
  have h' : turnRe (p+δ/2) (P.Z (P.lower q X)) ≤ P.mass (P.lower q X) :=
    le_trans (le_trans (le_abs_self _) (abs_turnRe_le ..)) (P.norm_Z_le_mass _)
  rw [P.add tk.ext, turnRe_add] at h'
  change P.mass (P.lower q B) ≤ _
  linarith [bisector P l d hk, bisector P l d hl, P.mass_nonneg K]

private theorem high_side (l : δ ≤ 1/2) (d : 0 < δ)
    (h : P.Ioc (p+δ) (p+1) X) :
    P.mass X + turnRe p (P.Z X) ≤ δ⁻¹ * turnIm p (P.Z X) := by
  have h' : P.Icc ((p+(1+δ)/2) - (1-δ)/2) ((p+(1+δ)/2) + (1-δ)/2) X := by
    convert show P.Icc (p+δ) (p+1) X from ⟨P.high_ge h.1, h.2⟩ using 1 <;> ring
  have hi := P.cos_mul_mass_le (by linarith) h'
  rw [turnRe_change _ p, show π*(p-(p+(1+δ)/2)) = -(π/2*δ + π/2) by ring,
    Real.cos_neg, Real.sin_neg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    show π*((1-δ)/2) = π/2-π/2*δ by ring, Real.cos_pi_div_two_sub] at hi
  have hm : 0 ≤ P.mass X + turnRe p (P.Z X) := by
    have := (abs_turnRe_le p _).trans (P.norm_Z_le_mass X)
    linarith [(abs_le.mp this).1]
  have hz := P.turnIm_nonneg (a := p) ⟨P.high_mono h.1 (by linarith), h.2⟩
  rw [le_inv_mul_iff₀ d]
  apply (mul_le_mul_of_nonneg_right (Real.le_sin_mul d.le (by linarith)) hm).trans
  linarith [mul_le_mul_of_nonneg_right (Real.cos_le_one (π/2*δ)) hz]

/-- Heart comparison error estimate.
Here X is the upper piece of the grade of a filtration step,
A the grade after the cut; B the comparison cone, assumed already
known to be in the heart. -/
public theorem comparison_error (t : C.ext A X B)
    (ha : P.High p A) (hb : P.Ioc p (p+1) B)
    (d : 0 < δ) (l : δ ≤ 1/2) :
    P.mass B + turnRe p (P.Z B) ≤
      3*P.mass (P.lower (p+δ) X) + δ⁻¹ * turnIm p (P.Z B) := by
  have hu := high_side P l d ⟨P.upper_high _ _, (hb.upper (p+δ)).2⟩
  have hl := mul_nonneg (inv_nonneg.mpr d.le) (P.turnIm_nonneg (hb.lower (p+δ)))
  have hr := (abs_turnRe_le p _).trans (P.norm_Z_le_mass (P.lower (p+δ) B))
  rw [P.mass_cut (p+δ) B, P.add (P.cut (p+δ) B).ext, turnRe_add, turnIm_add]
  linarith [(abs_le.mp hr).2, strip P l d.le t ha hb.1]

end Strip

public section

@[expose] noncomputable def mismatch {G : Type*} [AddCommGroup G] (W : C → G)
    (p : ℝ) (A X B : C) : G :=
  W (P.upper p A) + W (P.upper p B) - W (P.upper p X)

open CategoryTheory in
theorem mismatch_bound {G : Type*} [NormedAddCommGroup G] {W : C → G}
    (hw : IsCharge W) {K : ℝ} (hk : 0 ≤ K) (hb : ∀ Y, ‖W Y‖ ≤ K * P.mass Y)
    (t : C.ext A X B) (p : ℝ) (d : 0 < δ) (l : δ ≤ 1/2) :
    ‖P.mismatch W p A X B‖ ≤ K * (3*P.mass (P.piece p (p+δ) B) +
      δ⁻¹ * turnIm p (P.mismatch P.Z p A X B) - turnRe p (P.mismatch P.Z p A X B)) := by
  obtain ⟨f, _, tf⟩ := t
  obtain ⟨H, _, th⟩ := C.cone (P.upperMap p f)
  obtain ⟨L, _, tl⟩ := C.cone (P.lowerMap p f)
  obtain ⟨h, _, tc⟩ := P.ext_cut_cones tf th tl
  have high := P.high_upper_cone th
  obtain ⟨E, _, te⟩ := C.cone (P.liftInc p high h)
  have terr := te.oct_ext (P.cut_tri p B) (by rw [Cuts.liftInc_inc]; exact tc)
  have he : P.Ioc p (p+1) E :=
    ⟨P.high_right te.ext (P.upper_high ..) high (by linarith),
      P.low_left terr (P.low_lower_cone tl) (P.lower_low ..) (by linarith)⟩
  have ew : P.mismatch W p A X B = W E := by
    rw [mismatch, hw th.ext, hw te.ext]
    abel
  have ez : P.mismatch P.Z p A X B = P.Z E := by
    rw [mismatch, P.add th.ext, P.add te.ext]
    abel
  rw [ew, ez]
  exact (hb E).trans (mul_le_mul_of_nonneg_left
    (le_sub_iff_add_le.mpr (P.comparison_error te.ext high he d l)) hk)

theorem integral_mass_piece (X : C) (d : 0 ≤ δ) :
    Integrable (fun p => P.mass (P.piece p (p+δ) X)) ∧
    ∫ p, P.mass (P.piece p (p+δ) X) = δ * P.mass X := by
  let f p := P.mass (P.lower p X)
  have mono : Monotone f := P.monotone_mass_lower X
  have e : (fun p => P.mass (P.piece p (p+δ) X)) = fun p => f (p+δ) - f p :=
    funext fun _ => P.mass_piece (by linarith) X
  rw [e]
  obtain ⟨u, v, hu, hv⟩ := P.bounded X
  let a := u-δ
  let b := max a v
  have ab : a ≤ b := le_max_left ..
  have ha (p) (hp : p ≤ a+δ) : f p = 0 :=
    P.mass_of_isZero (P.lower_zero (P.high_mono hu (by simpa [a] using hp)))
  have hb (p) (hp : b ≤ p) : f p = P.mass X :=
    P.mass_lower_low (P.low_mono hv ((le_max_right ..).trans hp))
  have hz : ∀ p ∉ Set.Ioc a b, f (p+δ) - f p = 0 := by
    intro p hp
    by_cases h : a < p
    · have : b < p := lt_of_not_ge fun l => hp ⟨h, l⟩
      rw [hb _ (by linarith), hb _ this.le, sub_self]
    · rw [ha _ (by linarith), ha _ (by linarith), sub_self]
  have i : ∀ {x y}, IntervalIntegrable f volume x y := mono.intervalIntegrable
  have j : IntervalIntegrable (fun p => f (p+δ)) volume a b :=
    (show Monotone _ from fun _ _ h => mono (by gcongr)).intervalIntegrable
  constructor
  · refine (integrableOn_iff_integrable_of_support_subset ?_).mp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mp (j.sub i))
    exact fun p hp => by_contra fun h => hp (hz p h)
  · have ia : ∫ p in a+δ..a, f p = ∫ _ in a+δ..a, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_ge (by linarith)]
      exact fun p hp => ha p hp.2
    have ib : ∫ p in b+δ..b, f p = ∫ _ in b+δ..b, P.mass X := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_ge (by linarith)]
      exact fun p hp => hb p hp.1
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
      ← intervalIntegral.integral_of_le ab, intervalIntegral.integral_sub j i,
      intervalIntegral.integral_comp_add_right,
      intervalIntegral.integral_interval_sub_interval_comm i i i, ia, ib,
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_zero, smul_eq_mul]
    ring

theorem integral_mismatch_Z (t : C.ext A X B) :
    Integrable (fun p => ray (-p) * P.mismatch P.Z p A X B) ∧
      ∫ p, ray (-p) * P.mismatch P.Z p A X B =
        Complex.I * ↑((P.mass A + P.mass B - P.mass X) / π) := by
  have eq : (fun p => ray (-p) * P.mismatch P.Z p A X B) =
      (P.residue P.Z A 0 + P.residue P.Z B 0) - P.residue P.Z X 0 := by
    funext p
    simp only [residue, Pi.add_apply, Pi.sub_apply, mismatch, Set.indicator]
    split
    · rw [P.add t]
      ring
    · ring
  have tv (Y) : (P.mass Y : ℂ) = P.Z Y - Complex.I * π * ∫ p, P.residue P.Z Y 0 p := by
    simpa [tangent_Z] using P.bddCharge.tangent_eq Y 0
  have i := fun Y => P.bddCharge.integrable_residue Y 0
  rw [eq]
  refine ⟨((i A).add (i B)).sub (i X), ?_⟩
  rw [integral_sub' ((i A).add (i B)) (i X), integral_add' (i A) (i B)]
  push_cast
  rw [tv A, tv B, tv X, P.add t]
  generalize (∫ p, P.residue P.Z A 0 p) = a
  generalize (∫ p, P.residue P.Z B 0 p) = b
  generalize (∫ p, P.residue P.Z X 0 p) = x
  field_simp
  linear_combination (a + b - x) * (π:ℂ) * Complex.I_sq

theorem integral_mismatch {G : Type*} [NormedAddCommGroup G] {W : C → G}
    (hw : IsCharge W) {K : ℝ} (hk : 0 ≤ K) (hb : ∀ Y, ‖W Y‖ ≤ K * P.mass Y)
    (t : C.ext A X B) (d : 0 < δ) (l : δ ≤ 1/2) :
    Integrable (fun p => P.mismatch W p A X B) ∧
      ∫ p, ‖P.mismatch W p A X B‖ ≤
        K * (3 * (δ * P.mass B) + δ⁻¹ * ((P.mass A + P.mass B - P.mass X) / π)) := by
  let f p := P.mass (P.piece p (p+δ) B)
  let g p := ray (-p) * P.mismatch P.Z p A X B
  obtain ⟨hf, if'⟩ := P.integral_mass_piece B d.le
  obtain ⟨hg, ig⟩ := P.integral_mismatch_Z t
  change Integrable f at hf
  change Integrable g at hg
  have i₁ := (hf.const_mul 3).add (hg.im.const_mul δ⁻¹)
  have i₂ := i₁.sub hg.re
  have i := i₂.const_mul K
  have bd := fun p => P.mismatch_bound hw hk hb t p d l
  have ms := (show P.BddCharge W from ⟨hw, K, hk, hb⟩).upper_stronglyMeasurable
  have hmis : Integrable (fun p => P.mismatch W p A X B) :=
    i.mono' (((ms A).add (ms B)).sub (ms X)).aestronglyMeasurable
      (Eventually.of_forall bd)
  refine ⟨hmis, (integral_mono hmis.norm i bd).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, integral_sub' i₁ hg.re,
    integral_add' (hf.const_mul _) (hg.im.const_mul _),
    integral_const_mul, integral_const_mul, integral_im hg, integral_re hg]
  dsimp only [f, g]
  rw [if', ig]
  simp

end

end OAI.NumberTheory.Langlands.Price
