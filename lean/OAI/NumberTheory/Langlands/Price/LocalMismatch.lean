module

public import OAI.NumberTheory.Langlands.Price.Mismatch
import OAI.NumberTheory.Langlands.Price.Tangent
import OAI.NumberTheory.Langlands.Price.D
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Local mismatch estimate

For interchange tested against cuts on a subinterval, one can also
localize the strip term. The implicit real-part cancellation now
has a boundary cost, which one pays (on a slightly larger interval)
out of the total deficit as well. Variant on `vert:deficit` in Paper 5;
see `Mismatch`.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Price

open MeasureTheory Filter Set
open scoped Real

variable {C : TriCat.{0}} (P : Price C) {A X B : C} {a b δ : ℝ}


private def R (X : C) (p : ℝ) := turnRe p (P.Z (P.upper p X))

-- Primitive of the real-part term from the tangent (layer cake)
-- formula, applied to the high piece at the lower endpoint.
private theorem tail (X : C) (a : ℝ) :
    IntegrableOn (P.R X) (Ioi a) ∧ ∫ p in Ioi a, P.R X p = P.D a X / π := by
  let Y := P.upper a X
  let f := P.residue P.Z Y a
  have eq : (fun p => RCLike.re (f p)) = (Ici a).indicator (P.R X) := by
    funext p
    change (f p).re = _
    unfold f residue
    rcases lt_or_ge p a with h | h
    · have h' := P.high_mono (P.upper_high a X) h.le
      rw [P.Z_iso (P.upper_high_iso h').some, indicator_of_mem (mem_Iio.mpr h),
        indicator_of_notMem (mt mem_Ici.mp h.not_ge), sub_self, mul_zero, Complex.zero_re]
    · rw [P.Z_iso (P.cut_upper h X).upper.some, indicator_of_notMem (mt mem_Iio.mp h.not_gt),
        indicator_of_mem (mem_Ici.mpr h), sub_zero]
      rfl
  have i : Integrable f := P.bddCharge.integrable_residue Y a
  have ii := i.re
  rw [eq, integrable_indicator_iff measurableSet_Ici] at ii
  refine ⟨ii.mono_set Ioi_subset_Ici_self, ?_⟩
  rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici, ← eq,
    integral_re i, eq_div_iff Real.pi_ne_zero]
  have h := P.bddCharge.tangent_eq Y a
  rw [P.tangent_Z] at h
  have j := congrArg Complex.im h
  change (∫ p, f p).re * π = (ray (-a) * P.Z Y).im
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.I_mul_im, mul_assoc] at j
  rw [Complex.re_ofReal_mul] at j
  linarith only [j]

private def G (A X B : C) (p : ℝ) := ray (-p) * P.mismatch P.Z p A X B

private theorem tail_mismatch (A X B : C) (p : ℝ) :
    (∫ q in Ioi p, (P.G A X B q).re) = (P.G A X B p).im / π := by
  have : (fun q => (P.G A X B q).re) = (P.R A + P.R B) - P.R X := by
    funext q
    rw [G, mismatch, mul_sub, mul_add, Complex.sub_re, Complex.add_re]
    rfl
  rw [this, integral_sub' ((P.tail A p).1.add (P.tail B p).1) (P.tail X p).1,
    integral_add' (P.tail A p).1 (P.tail B p).1, (P.tail A p).2, (P.tail B p).2,
    (P.tail X p).2, ← add_div, ← sub_div, G, mismatch, mul_sub, mul_add,
    Complex.sub_im, Complex.add_im]
  rfl

-- Average to find the upper boundary. The imaginary component is
-- nonnegative with integral equal to deficit divided by π; it
-- controls the real-part integral by the primitive identity.
private theorem boundary (t : C.ext A X B) (ab : a ≤ b) (d : 0 < δ) :
    let g := P.G A X B
    ∃ c ∈ Icc b (b + δ),
      δ⁻¹ * (∫ p in Ioc a c, (g p).im) - (∫ p in Ioc a c, (g p).re)
        ≤ δ⁻¹ * (P.mass A + P.mass B - P.mass X) := by
  intro g
  let D := P.mass A + P.mass B - P.mass X
  have i : Integrable g := (P.integral_mismatch_Z t).1
  have n p : 0 ≤ (g p).im := by
    unfold g
    rw [G, mismatch, mul_sub, mul_add, Complex.sub_im, Complex.add_im]
    exact sub_nonneg.mpr (P.D_triangle p t)
  have tot (s : Set ℝ) : ∫ p in s, (g p).im ≤ D / π := by
    refine (setIntegral_le_integral i.im (Eventually.of_forall n)).trans ?_
    rw [integral_im i]
    unfold g G
    rw [(P.integral_mismatch_Z t).2]
    simp [D]
  obtain ⟨c, ⟨bc, hc⟩, j⟩ := exists_le_setAverage
    (s := Ioc b (b + δ)) (by simp [d]) (by simp) (i.im.integrableOn)
  have jc : (g c).im ≤ δ⁻¹ * (D / π) := by
    rw [setAverage_eq, smul_eq_mul, Real.volume_real_Ioc_of_le
      (show b ≤ b + δ by linarith), add_sub_cancel_left] at j
    exact j.trans (mul_le_mul_of_nonneg_left (tot _) (by positivity))
  refine ⟨c, ⟨bc.le, hc⟩, ?_⟩
  have ac := ab.trans bc.le
  have tail p : (∫ q in Ioi p, (g q).re) = (g p).im / π := P.tail_mismatch ..
  rw [← intervalIntegral.integral_of_le ac (f := fun q => (g q).re),
    ← intervalIntegral.integral_Ioi_sub_Ioi (f := fun p => (g p).re)
      i.re.integrableOn ac, tail, tail]
  calc
    _ ≤ δ⁻¹ * (D / π) - (0 - δ⁻¹ * (D / π)) :=
      sub_le_sub (mul_le_mul_of_nonneg_left (tot _) (by positivity))
        (sub_le_sub (div_nonneg (n a) Real.pi_pos.le)
          ((div_le_self (n c) ((by norm_num : (1 : ℝ) ≤ 2).trans Real.two_le_pi)).trans jc))
    _ = δ⁻¹ * (D / π * 2) := by ring
    _ ≤ δ⁻¹ * D := by
      have : 0 ≤ D / π := (integral_nonneg n).trans (tot univ)
      gcongr
      exact (mul_le_mul_of_nonneg_left Real.two_le_pi this).trans_eq
        (div_mul_cancel₀ _ Real.pi_ne_zero)

private theorem subpiece {a p q b} (ap : a ≤ p) (pq : p ≤ q) (qb : q ≤ b) (X : C) :
    P.mass (P.piece p q X) = P.mass (P.piece p q (P.piece a b X)) := by
  have i := (P.lower_iso q (P.cut_piece ap (pq.trans qb) X).upper.some).some
  exact ((P.mass_iso i).trans (P.mass_iso (P.cut_piece pq qb X).lower.some)).symm

/-- The upper-cut mismatch integrated locally. Same two payments as on
the whole line: a strip term paid here by the mass in a slightly larger
interval of the *last-object* spectrum; and a total deficit term. -/
public theorem integral_mismatch_local {G' : Type*} [NormedAddCommGroup G'] {W : C → G'}
    (hw : IsCharge W) {K : ℝ} (hk : 0 ≤ K) (hb : ∀ Y, ‖W Y‖ ≤ K * P.mass Y)
    (t : C.ext A X B) (ab : a ≤ b) (d : 0 < δ) (l : δ ≤ 1/2) :
    (∫ p in Ioc a b, ‖P.mismatch W p A X B‖) ≤
      K * (3 * δ * P.mass (P.piece a (b + 2 * δ) B) +
        δ⁻¹ * (P.mass A + P.mass B - P.mass X)) := by
  let Y := P.piece a (b + 2 * δ) B
  let f p := P.mass (P.piece p (p + δ) Y)
  let g := P.G A X B
  obtain ⟨c, ⟨bc, hc⟩, h⟩ := P.boundary t ab d
  have i := (P.integral_mismatch hw hk hb t d l).1.norm
  refine (setIntegral_mono_set i.integrableOn
    (Eventually.of_forall fun _ => norm_nonneg _)
    (Ioc_subset_Ioc_right bc).eventuallyLE).trans ?_
  have hf : Integrable f := (P.integral_mass_piece Y d.le).1
  have hg : Integrable g := (P.integral_mismatch_Z t).1
  have i₁ := (hf.const_mul 3).add (hg.im.const_mul δ⁻¹)
  refine (setIntegral_mono_on i.integrableOn
    ((i₁.sub hg.re).const_mul K).integrableOn measurableSet_Ioc (fun p hp => ?_)).trans ?_
  · rcases hp with ⟨ap, pc⟩
    have e : P.mass (P.piece p (p + δ) B) = f p :=
      P.subpiece ap.le (by linarith) (by linarith) B
    have v := P.mismatch_bound hw hk hb t p d l
    rw [e] at v
    exact v
  rw [integral_const_mul, integral_sub' i₁.integrableOn hg.re.integrableOn,
    integral_add' (hf.const_mul _).integrableOn (hg.im.const_mul _).integrableOn,
    integral_const_mul, integral_const_mul, add_sub_assoc, mul_assoc 3 δ]
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) h) hk
  exact (setIntegral_le_integral hf
    (Eventually.of_forall fun _ => P.mass_nonneg _)).trans_eq
    (P.integral_mass_piece Y d.le).2

end OAI.NumberTheory.Langlands.Price
