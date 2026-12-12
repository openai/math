module

public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Germ
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Further growth lemmas -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter

variable {ι : Type*} {u : Ultrafilter ι}

namespace LogScale

variable (r : LogScale u) {A : Type*}

section
variable [NormedField A]

lemma not_low_one : ¬ r.Low (1 : UltraGerm u A) := by
  change ¬ r.Low (seqGerm u (fun _ => (1 : A)))
  rw [low_seqGerm]
  rintro ⟨c, hc, h⟩
  obtain ⟨i, hi, hi'⟩ := (h.and (r.grows.eventually (eventually_gt_atTop 0))).exists
  rw [norm_one, Real.one_le_exp_iff] at hi
  exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hi').not_ge hi

lemma bound_of_not_bound_inv {x : UltraGerm u A} {c : ℝ} (h : ¬ r.Bound x⁻¹ c) :
    r.Bound x (-c) := by
  induction x using Germ.inductionOn with | _ x =>
  rw [show (x : UltraGerm u A)⁻¹ = seqGerm u x⁻¹ from rfl, bound_seqGerm, ← Ultrafilter.eventually_not] at h
  refine (bound_seqGerm r x _).mpr ?_
  filter_upwards [h] with i hi
  rw [not_le, Pi.inv_apply, norm_inv] at hi
  rw [neg_mul, Real.exp_neg, ← inv_inv ‖x i‖]
  simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos _) hi.le

lemma low_iff_not_sub_inv {x : UltraGerm u A} (hx : x ≠ 0) : r.Low x ↔ ¬ r.Sub x⁻¹ := by
  constructor
  · intro h k
    have := h.low_mul k
    rw [mul_inv_cancel₀ hx] at this
    exact r.not_low_one this
  · intro h
    change ¬ ∀ c, 0 < c → _ at h
    push Not at h
    obtain ⟨c, hc, h⟩ := h
    exact ⟨c, hc, r.bound_of_not_bound_inv h⟩

-- See also ExpScale.not_tiny_iff_inv for sequences.
lemma tiny_iff_not_mild_inv {x : UltraGerm u A} (hx : x ≠ 0) : r.Tiny x ↔ ¬ r.Mild x⁻¹ := by
  constructor
  · intro h k
    have := h.tiny_mul k
    rw [mul_inv_cancel₀ hx] at this
    exact r.not_low_one this.toLow
  · exact fun h c hc => r.bound_of_not_bound_inv fun k => h ⟨c, hc, k⟩

end

def pow (a : ℝ) (ha : 0 < a) : LogScale u :=
  ⟨fun i => r.height i ^ a, (tendsto_rpow_atTop ha).comp r.grows⟩

lemma pow_gap {a b : ℝ} (h : a < b) (c : ℝ) :
    ∀ᶠ i in u, c * r.height i ^ a ≤ r.height i ^ b := by
  filter_upwards [r.grows.eventually (eventually_gt_atTop 0),
    ((tendsto_rpow_atTop (sub_pos.mpr h)).comp r.grows).eventually
      (eventually_ge_atTop c)] with i hi hb
  change c ≤ r.height i ^ (b - a) at hb
  rwa [Real.rpow_sub hi, le_div_iff₀ (by positivity)] at hb

end LogScale

/-- Functoriality for a family of ring maps. -/
def flash (u : Ultrafilter ι) {A B : Type*} [Semiring A] [Semiring B] (f : ι → A →+* B) :
    UltraGerm u A →+* UltraGerm u B where
  toFun := Germ.map₂ (fun i a => f i a) (seqGerm u id)
  map_zero' := Germ.coe_eq.mpr (.of_forall (fun _ => map_zero _))
  map_one' := Germ.coe_eq.mpr (.of_forall (fun _ => map_one _))
  map_add' x y := by
    induction x using Germ.inductionOn; induction y using Germ.inductionOn
    apply Germ.coe_eq.mpr
    exact .of_forall (fun _ => map_add ..)
  map_mul' x y := by
    induction x using Germ.inductionOn; induction y using Germ.inductionOn
    apply Germ.coe_eq.mpr
    exact .of_forall (fun _ => map_mul ..)

lemma flash_fleck (u : Ultrafilter ι) {A B : Type*} [Semiring A] [Semiring B]
    (f : ι → A →+* B) (x : ι → A) :
    flash u f (seqGerm u x) = seqGerm u (fun i => f i (x i)) := rfl

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
