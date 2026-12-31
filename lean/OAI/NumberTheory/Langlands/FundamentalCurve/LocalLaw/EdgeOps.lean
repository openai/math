module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.LocalMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Working with edge measurements
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open MeasureTheory Set
open scoped ENNReal Pointwise

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {I : Type} {z : I → ℝ} {p q : ℝ}

lemma isOpen_allowed (p q : ℝ) : IsOpen (allowed (D := D) p q) := by
  by_cases h : period D = 0
  · simp only [allowed, h, ne_eq, not_true_eq_false, false_or]
    exact isOpen_ne_fun continuous_const (continuous_scale.mul continuous_const)
  · simp [allowed,h]

lemma allowed_eq (h : period D ≠ 0) (p q : ℝ) : allowed (D := D) p q = univ := by
  simp [allowed,h]

lemma addresses_eq {i j : I} (hij : i ≠ j) :
    addresses (D := D) z i j = allowed (z i) (z j) := by
  simp [addresses,hij]

lemma isOpen_addresses (z : I → ℝ) (i j) : IsOpen (addresses (D := D) z i j) := by
  refine (isOpen_allowed ..).inter ?_
  by_cases h : i = j
  · simp only [h, true_implies]
    exact isOpen_ne_fun continuous_id continuous_const
  · simp [h]

lemma locFin_lam : LocFin ({1}ᶜ : Set D) lam :=
  fun K h s => locallyFiniteOff_lam K h (fun e => s e rfl)

lemma isCompact_slice (t : ℝ) : IsCompact (slice (D := D) t) :=
  isProperMap_time.isCompact_preimage isCompact_singleton

lemma inv_allowed (p q : ℝ) :
    Inv.inv ⁻¹' (allowed (D := D) p q) = allowed q p := by
  ext a
  simp only [allowed, mem_preimage, mem_ofPred, scale_inv]
  rw [ne_comm (a := p), ne_eq ((scale a)⁻¹ * q), inv_mul_eq_iff_eq_mul₀ (scale_pos a).ne']

lemma shift_allowed (a b : D) {c p' q' : ℝ} (hc : c ≠ 0)
    (hp : p' * scale a = c * p) (hq : q' * scale b = c * q) :
    (fun u => a * u * b⁻¹) ⁻¹' allowed p q = allowed p' q' := by
  ext u
  have A := (scale_pos a).ne'
  have B := (scale_pos b).ne'
  simp only [allowed, mem_preimage, mem_ofPred, ne_eq, scale_mul, scale_inv]
  have e : scale a * (scale u * q') = c * (scale a * scale u * (scale b)⁻¹ * q) := by
    calc
      _ = scale a * scale u * (scale b)⁻¹ * (q' * scale b) := by field_simp
      _ = _ := by rw [hq]; ring
  refine or_congr Iff.rfl ?_
  rw [← mul_right_inj' hc, ← e, ← hp, mul_comm p', mul_right_inj' A]

variable {f : D → ℝ}

lemma TestOn.checkTest (hf : TestOn (allowed p q) f) :
    TestOn (allowed q p) (checkTest f) := by
  rw [← inv_allowed]
  exact (hf.comp (Homeomorph.inv D).isProperMap).mul_left (continuous_scale.comp continuous_inv)

lemma NTest.checkTest (hf : NTest (allowed p q) f) :
    NTest (allowed q p) (checkTest f) :=
  ⟨hf.toTestOn.checkTest, fun u => mul_nonneg (scale_pos _).le (hf.nonneg u⁻¹)⟩

lemma checkTest_checkTest (f : D → ℝ) : checkTest (checkTest f) = f := by
  funext u
  simp [checkTest, (scale_pos u).ne']

lemma TestOn.liftTest (hf : TestOn (allowed p q) f)
    (a b : D) {c p' q' : ℝ} (hc : c ≠ 0)
    (hp : p' * scale a = c * p) (hq : q' * scale b = c * q) :
    TestOn (allowed p' q') (liftTest a b f) := by
  rw [← shift_allowed a b hc hp hq]
  exact (hf.comp ((Homeomorph.mulLeft a).trans (Homeomorph.mulRight b⁻¹)).isProperMap).mul_left
    continuous_const

lemma NTest.liftTest (hf : NTest (allowed p q) f)
    (a b : D) {c p' q' : ℝ} (hc : c ≠ 0)
    (hp : p' * scale a = c * p) (hq : q' * scale b = c * q) :
    NTest (allowed p' q') (liftTest a b f) :=
  ⟨hf.toTestOn.liftTest a b hc hp hq, fun _ => mul_nonneg (scale_pos _).le (hf.nonneg _)⟩

lemma liftTest_comp (a b c d : D) (f : D → ℝ) :
    liftTest c d (liftTest a b f) = liftTest (a*c) (b*d) f := by
  funext u
  simp only [liftTest, scale_mul, mul_inv_rev, mul_assoc]
  rw [mul_left_comm]

lemma liftTest_one (f : D → ℝ) : liftTest 1 1 f = f := by
  funext u
  simp [liftTest]

namespace Edges.Good

variable {E : Edges D I} {i j : I}

lemma local_edge (h : E.Good z) (hij : i ≠ j) (ω) :
    LocalOn (allowed (z i) (z j)) (E.S i j ω) :=
  addresses_eq (D := D) (z := z) hij ▸ h.localOn i j ω

lemma continuous_score (h : E.Good z) (hij : i ≠ j)
    (hf : NTest (allowed (z i) (z j)) f) : Continuous (E.score i j f) :=
  h.continuous ⟨_,_,_,hij,hf⟩

lemma check_score (h : E.Good z) (hij : i ≠ j)
    (hf : NTest (allowed (z i) (z j)) f) (ω) :
    E.score j i (checkTest f) ω = E.score i j f ω :=
  h.check ⟨_,_,_,hij,hf⟩ ω

end Edges.Good

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
