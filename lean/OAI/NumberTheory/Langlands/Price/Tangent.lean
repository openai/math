module

public import OAI.NumberTheory.Langlands.Price.TangentDef
public import OAI.NumberTheory.Langlands.Price.Sends.Supports
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import all OAI.NumberTheory.Langlands.Price.TangentDef
import OAI.NumberTheory.Langlands.PhaseCore
import OAI.NumberTheory.Langlands.Price.Compare
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Supporting tangents for mass

The idea is that on a narrow piece of phase ϕ a variation W of the central
charge contributes to the mass variation via the real part relative to ϕ.
To integrate this, use the window formula for mass. When moving to a nearby
price with charge W, the D-support inequality gives a lower bound identifying
the tangent direction.
-/

public section

/-!
## Bounded charges
-/

namespace OAI.NumberTheory.Langlands.Price

variable {C : TriCat} (P : Price C)

lemma bddCharge : P.BddCharge P.Z :=
  ⟨P.isCharge, 1, by norm_num, fun X => by simpa using P.norm_Z_le_mass X⟩

variable {P} {E : Type*} [NormedAddCommGroup E] {W V : C → E}

namespace BddCharge

lemma of_bound {K : ℝ} (hw : IsCharge W) (hb : ∀ X, ‖W X‖ ≤ K * P.mass X) :
    P.BddCharge W :=
  ⟨hw, max K 0, le_max_right ..,
    fun X => (hb X).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (P.mass_nonneg X))⟩

lemma add (h : P.BddCharge W) (g : P.BddCharge V) : P.BddCharge (fun X => W X + V X) := by
  obtain ⟨K, _, hk⟩ := h.bound
  obtain ⟨L, _, hl⟩ := g.bound
  apply of_bound (K := K + L)
  · intro A X B t
    dsimp only
    rw [h.charge t, g.charge t]
    exact add_add_add_comm ..
  · intro X
    rw [add_mul]
    exact (norm_add_le ..).trans (add_le_add (hk X) (hl X))

lemma neg (h : P.BddCharge W) : P.BddCharge (fun X => -W X) := by
  obtain ⟨K, _, hk⟩ := h.bound
  apply of_bound (K := K)
  · intro A X B t
    simp only [h.charge t, neg_add]
  · simpa using hk

lemma sub (h : P.BddCharge W) (g : P.BddCharge V) : P.BddCharge (fun X => W X - V X) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma smul {R : Type*} [NormedField R] [NormedSpace R E]
    (h : P.BddCharge W) (a : R) : P.BddCharge (fun X => a • W X) := by
  obtain ⟨K, _, hk⟩ := h.bound
  apply of_bound (K := ‖a‖ * K)
  · intro A X B t
    simp only [h.charge t, smul_add]
  · intro X
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hk X) (norm_nonneg _)

lemma mul {W : C → ℂ} (h : P.BddCharge W) (a : ℂ) : P.BddCharge (fun X => a * W X) := h.smul a

end BddCharge

end OAI.NumberTheory.Langlands.Price

/-!
## Integrating bounded charges
-/

namespace OAI.NumberTheory.Langlands.Price

open MeasureTheory Filter Topology
open scoped Real

variable {C : TriCat} {P : Price C} {p q : ℝ}

namespace BddCharge

section

variable {E : Type*} [NormedAddCommGroup E] {W : C → E} (h : P.BddCharge W)

include h

lemma piece_eq (l : p ≤ q) (X : C) :
    W (P.piece p q X) = W (P.upper p X) - W (P.upper q X) := by
  rw [h.charge (P.cut_upper l X).ext]
  abel

private lemma norm_sub {K : ℝ} (hb : ∀ X, ‖W X‖ ≤ K * P.mass X) (p q : ℝ) (X : C) :
    ‖W (P.upper p X) - W (P.upper q X)‖ ≤
      K * |P.mass (P.lower p X) - P.mass (P.lower q X)| := by
  wlog l : p ≤ q generalizing p q
  · rw [norm_sub_rev, abs_sub_comm]
    exact this q p (le_of_not_ge l)
  rw [← h.piece_eq l, abs_sub_comm, ← P.mass_piece l, abs_of_nonneg (P.mass_nonneg _)]
  exact hb _

lemma upper_continuousWithinAt {s : Set ℝ} {X : C}
    (hc : ContinuousWithinAt (fun t => P.mass (P.lower t X)) s p) :
    ContinuousWithinAt (fun t => W (P.upper t X)) s p := by
  obtain ⟨K, _, hb⟩ := h.bound
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun t => h.norm_sub hb t p X)
  simpa using (hc.tendsto.sub_const (P.mass (P.lower p X))).abs.const_mul K

lemma upper_stronglyMeasurable (X : C) :
    StronglyMeasurable (fun t => W (P.upper t X)) := by
  apply StronglyMeasurable.of_countable_not_continuousAt
  apply (P.monotone_mass_lower X).countable_not_continuousAt.mono
  intro p hp hc
  apply hp
  rw [← continuousWithinAt_univ]
  exact h.upper_continuousWithinAt hc.continuousWithinAt

lemma upper_integrableOn (X : C) {s : Set ℝ} (hs : volume s < ⊤) :
    IntegrableOn (fun t => W (P.upper t X)) s :=
  let ⟨K, hK, hb⟩ := h.bound
  IntegrableOn.of_bound hs (h.upper_stronglyMeasurable X).aestronglyMeasurable (K * P.mass X)
    (Eventually.of_forall fun t => (hb _).trans (mul_le_mul_of_nonneg_left
      (P.mass_upper_le t X) hK))

end
end BddCharge

/-- Weighted high tail of W, with the step model at ϕ subtracted. -/
@[expose] noncomputable def residue (P : Price C) (W : C → ℂ) (X : C) (ϕ t : ℝ) : ℂ :=
  ray (-t) * (W (P.upper t X) - (Set.Iio ϕ).indicator (fun _ => W X) t)

namespace BddCharge

variable {W : C → ℂ} {X : C} {a b ϕ : ℝ}

variable (h : P.BddCharge W)
include h

lemma support_residue (hx : P.Icc a b X) (ha : a ≤ ϕ) (hb : ϕ ≤ b) :
    Function.support (P.residue W X ϕ) ⊆ Set.Icc a b := by
  intro t ht
  constructor
  · by_contra! l
    apply ht
    rw [residue, Set.indicator_of_mem (Set.mem_Iio.mpr (l.trans_le ha)),
      h.charge.iso (P.upper_high_iso (hx.1 l)).some, sub_self, mul_zero]
  · by_contra! l
    apply ht
    have n : t ∉ Set.Iio ϕ := not_lt.mpr (hb.trans l.le)
    rw [residue, Set.indicator_of_notMem n,
      h.charge.isZero (P.upper_zero (P.low_mono hx.2 l.le)), sub_self, mul_zero]

lemma norm_residue_le {K : ℝ} (hK : 0 ≤ K) (hb : ∀ Y, ‖W Y‖ ≤ K * P.mass Y) (X : C)
    (ϕ t : ℝ) : ‖P.residue W X ϕ t‖ ≤ K * P.mass X := by
  rw [residue, norm_mul, norm_ray, one_mul]
  by_cases ht : t ∈ Set.Iio ϕ
  · rw [Set.indicator_of_mem ht, h.charge (P.cut t X).ext, sub_add_cancel_left, norm_neg]
    exact (hb _).trans (mul_le_mul_of_nonneg_left (P.mass_lower_le ..) hK)
  · rw [Set.indicator_of_notMem ht, sub_zero]
    exact (hb _).trans (mul_le_mul_of_nonneg_left (P.mass_upper_le ..) hK)

lemma integrable_residue (X : C) (ϕ : ℝ) : Integrable (P.residue W X ϕ) := by
  obtain ⟨a, b, hx, lx⟩ := P.bounded X
  have hx' : P.Icc (min a ϕ) (max b ϕ) X :=
    ⟨P.high_ge (P.high_mono hx (min_le_left ..)), P.low_mono lx (le_max_left ..)⟩
  rw [← integrableOn_iff_integrable_of_support_subset
    (h.support_residue hx' (min_le_right ..) (le_max_right ..))]
  obtain ⟨K, hK, hb⟩ := h.bound
  refine IntegrableOn.of_bound (by simp) ?_ _ (Eventually.of_forall (h.norm_residue_le hK hb X ϕ))
  exact ((continuous_ray.comp continuous_neg).stronglyMeasurable.mul
    ((h.upper_stronglyMeasurable X).sub
      (stronglyMeasurable_const.indicator measurableSet_Iio))).aestronglyMeasurable

private lemma decomp (X : C) (ϕ t : ℝ) :
    ray (-t) * W (P.piece t (t+1) X) =
      P.residue W X ϕ t + P.residue W X ϕ (t+1) +
        (Set.Ico (ϕ-1) ϕ).indicator (fun u => ray (-u) * W X) t := by
  rw [h.piece_eq (by linarith), residue, residue]
  have e : ray (-(t+1)) = -ray (-t) := by
    rw [← neg_eq_iff_eq_neg, ← ray_add_one]
    congr 1
    ring
  rw [e]
  simp only [Set.indicator, Set.mem_Iio, Set.mem_Ico, sub_le_iff_le_add]
  rcases lt_or_ge (t+1) ϕ with l|l
  · rw [ite_eq_left (by linarith), ite_eq_left l, ite_eq_right (by rintro ⟨a,_⟩; exact l.not_ge a)]
    ring
  · rcases lt_or_ge t ϕ with l'|l'
    · rw [ite_eq_left l', ite_eq_right l.not_gt, ite_eq_left ⟨l,l'⟩]
      ring
    · rw [ite_eq_right l'.not_gt, ite_eq_right l.not_gt, ite_eq_right (fun h => l'.not_gt h.2)]
      ring

omit h in
private lemma step_int (z : ℂ) (ϕ : ℝ) :
    Integrable ((Set.Ico (ϕ-1) ϕ).indicator fun u => ray (-u) * z) :=
  (integrable_indicator_iff measurableSet_Ico).mpr
    (((continuous_ray.comp continuous_neg).mul continuous_const).integrableOn_Icc.mono_set
      Set.Ico_subset_Icc_self)

lemma integrable_window (X : C) :
    Integrable (fun t => ray (-t) * W (P.piece t (t+1) X)) := by
  simp_rw [h.decomp X 0]
  have hi := h.integrable_residue X 0
  exact (hi.add (hi.comp_add_right 1)).add (step_int ..)

omit h in
private lemma ray_int (ϕ : ℝ) :
    ∫ t in Set.Ico (ϕ-1) ϕ, ray (-t) = (2*ray (-ϕ))/(-Complex.I * π) := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : ϕ-1 ≤ ϕ)]
  have e (t : ℝ) : ray (-t) = Complex.exp (-Complex.I * π * t) := by
    unfold ray
    push_cast
    congr 1
    ring
  simp_rw [e]
  rw [integral_exp_mul_complex, ← e, ← e (ϕ-1), show -(ϕ-1) = -ϕ + 1 by ring,
    ray_add_one]
  · ring
  · exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by exact_mod_cast Real.pi_ne_zero)

omit h in
lemma _root_.OAI.NumberTheory.Langlands.Price.tangent_eq_integral (P : Price C) (W : C → ℂ) (X : C) :
    P.tangent W X =
      -Complex.I * (π / 2) * ∫ t, ray (-t) * W (P.piece t (t+1) X) :=
  by unfold tangent; rfl

lemma tangent_eq (X : C) (ϕ : ℝ) :
    P.tangent W X =
      ray (-ϕ) * W X - Complex.I * π * ∫ t, P.residue W X ϕ t := by
  have hi := h.integrable_residue X ϕ
  rw [tangent_eq_integral]
  simp_rw [h.decomp X ϕ]
  have hi' : Integrable (fun t => P.residue W X ϕ t + P.residue W X ϕ (t+1)) :=
    hi.add (hi.comp_add_right 1)
  rw [integral_add hi' (step_int ..),
    integral_add hi (hi.comp_add_right 1), integral_add_right_eq_self,
    integral_indicator measurableSet_Ico, integral_mul_const, ray_int]
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

lemma norm_tangent_sub_le {d K : ℝ} (hK : 0 ≤ K) (hb : ∀ Y, ‖W Y‖ ≤ K * P.mass Y)
    (hd : 0 ≤ d) (hx : P.Icc (ϕ-d) (ϕ+d) X) :
    ‖P.tangent W X - ray (-ϕ) * W X‖ ≤ 2 * π * d * (K * P.mass X) := by
  rw [h.tangent_eq X ϕ, sub_right_comm, sub_self, zero_sub, norm_neg, norm_mul,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (show ∀ t ∉ Set.Icc (ϕ-d) (ϕ+d), P.residue W X ϕ t = 0 from
      fun _ hn => not_ne_iff.mp fun hz =>
        hn (h.support_residue hx (by linarith) (by linarith) hz))]
  have bnd := norm_setIntegral_le_of_norm_le_const (s := Set.Icc (ϕ-d) (ϕ+d)) (μ := volume)
    (by simp) (fun t _ => h.norm_residue_le hK hb X ϕ t)
  rw [Real.volume_real_Icc_of_le (by linarith)] at bnd
  exact (mul_le_mul_of_nonneg_left bnd Real.pi_pos.le).trans (by ring_nf; exact le_rfl)

end BddCharge
end OAI.NumberTheory.Langlands.Price

/-!
## Supporting mass tangents
-/

namespace OAI.NumberTheory.Langlands.Price

open MeasureTheory Filter Topology CategoryTheory
open scoped Real

variable {C E : TriCat} {P : Price C} {W V : C → ℂ}
  {A X B : C} {p K : ℝ}

namespace BddCharge

lemma tangent_split (h : P.BddCharge W) (t : P.IsCut p A X B) :
    P.tangent W X = P.tangent W A + P.tangent W B := by
  rw [P.tangent_eq_integral, P.tangent_eq_integral, P.tangent_eq_integral, ← mul_add,
    ← integral_add (h.integrable_window A) (h.integrable_window B)]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun q => by
    dsimp only
    rw [h.charge (t.map_piece q (q+1)).ext, mul_add]

lemma tangent_add (h : P.BddCharge W) (g : P.BddCharge V) (X : C) :
    P.tangent (fun Y => W Y + V Y) X = P.tangent W X + P.tangent V X := by
  simp only [P.tangent_eq_integral, mul_add,
    integral_add (h.integrable_window X) (g.integrable_window X)]

lemma tangent_sub (h : P.BddCharge W) (g : P.BddCharge V) (X : C) :
    P.tangent (fun Y => W Y - V Y) X = P.tangent W X - P.tangent V X := by
  simp only [P.tangent_eq_integral, mul_sub,
    integral_sub (h.integrable_window X) (g.integrable_window X)]

end BddCharge

lemma tangent_mul (P : Price C) (a : ℂ) (W : C → ℂ) (X : C) :
    P.tangent (fun Y => a * W Y) X = a * P.tangent W X := by
  simp_rw [P.tangent_eq_integral, mul_left_comm _ a, integral_const_mul]
  ring

/-- A subadditive error bounded to first order in band width is nonpositive. -/
lemma nonpos_of_narrow (P : Price C) (f : C → ℝ) (B : ℝ)
    (hf : ∀ ⦃p A X B'⦄, P.IsCut p A X B' → f X ≤ f A + f B')
    (h : ∀ ⦃d p X⦄, 0 < d → d < 1/2 → P.Ioc (p-d) (p+d) X → f X ≤ d * B * P.mass X)
    (X : C) : f X ≤ 0 := by
  have ht : Tendsto (fun d => d * B * P.mass X) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have t := tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))
    simpa using (t.mul_const B).mul_const (P.mass X)
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with d hd
  clear ht
  induction X using P.toCuts.induction_centered hd.1 with
  | small p Y hy => exact h hd.1 hd.2 hy
  | step p A Y C t a b =>
    rw [P.mass_split t, mul_add]
    exact (hf t).trans (add_le_add a b)

lemma BddCharge.norm_tangent_le (h : P.BddCharge W)
    (hb : ∀ Y, ‖W Y‖ ≤ K * P.mass Y) (X : C) :
    ‖P.tangent W X‖ ≤ K * P.mass X := by
  obtain ⟨L, hL, hl⟩ := h.bound
  rw [← sub_nonpos]
  refine P.nonpos_of_narrow (fun X => ‖P.tangent W X‖ - K * P.mass X) (2 * π * L) ?_ ?_ X
  · intro p A X B t
    rw [h.tangent_split t, P.mass_split t, mul_add]
    linarith [norm_add_le (P.tangent W A) (P.tangent W B)]
  · intro d p X hd _ hx
    have u := h.norm_tangent_sub_le hL hl hd.le ⟨P.high_ge hx.1, hx.2⟩
    have v : ‖ray (-p) * W X‖ ≤ K * P.mass X := by
      simpa [norm_mul] using hb X
    linarith [norm_sub_norm_le (P.tangent W X) (ray (-p) * W X)]

lemma BddCharge.integrable_turnIm_piece (h : P.BddCharge W) (X : C) :
    Integrable (fun t => turnIm t (W (P.piece t (t+1) X))) :=
  (h.integrable_window X).im

lemma BddCharge.tangent_re (h : P.BddCharge W) (X : C) :
    (P.tangent W X).re = π / 2 * ∫ t, turnIm t (W (P.piece t (t+1) X)) := by
  simp only [P.tangent_eq_integral, turnIm]
  change _ = _ * ∫ (t : ℝ), RCLike.im (ray (-t) * W (P.piece t (t+1) X))
  rw [integral_im (h.integrable_window X)]
  simp [Complex.mul_re, Complex.mul_im]

lemma tangent_Z (P : Price C) (X : C) :
    P.tangent P.Z X = (P.mass X : ℂ) := by
  have h := P.bddCharge.tangent_re X
  change _ = π / 2 * ∫ p, P.r p X at h
  rw [P.integral_r, ← mul_assoc, show π / 2 * (2 / π) = 1 by field_simp [Real.pi_ne_zero], one_mul] at h
  have h' : ‖P.tangent P.Z X‖ ≤ 1 * P.mass X :=
    P.bddCharge.norm_tangent_le (fun Y => by simpa using P.norm_Z_le_mass Y) X
  apply Complex.ext
  · exact h
  · rw [Complex.ofReal_im]
    have h2 := Complex.sq_norm (P.tangent P.Z X)
    rw [Complex.normSq_apply, h] at h2
    nlinarith [norm_nonneg (P.tangent P.Z X)]

lemma Sends.tangent_le {Q : Price E} {F : C ⥤ E} {d : ℝ}
    (h : P.Sends Q F d) (hd : d ≤ 1) (hf : TriCat.Exact F)
    (hb : P.BddCharge (fun Y => Q.Z (F.obj Y))) (X : C) :
    (P.tangent (fun Y => Q.Z (F.obj Y)) X).re ≤ Q.mass (F.obj X) := by
  rw [hb.tangent_re]
  calc
    _ ≤ π / 2 * ∫ t, Q.r t (F.obj X) :=
      mul_le_mul_of_nonneg_left
        (integral_mono (hb.integrable_turnIm_piece X) (Q.integrable_r (F.obj X))
          (fun t => h.turnIm_le_r hd hf t X)) (by positivity)
    _ = _ := by rw [Q.integral_r]; field_simp [Real.pi_ne_zero]

lemma Disp.tangent_le {Q : Price C} {d : ℝ} (h : P.Disp Q d)
    (hd : d ≤ 1) (hb : P.BddCharge Q.Z) (X : C) :
    (P.tangent Q.Z X).re ≤ Q.mass X :=
  h.sends.tangent_le hd C.exact_id hb X

end OAI.NumberTheory.Langlands.Price
