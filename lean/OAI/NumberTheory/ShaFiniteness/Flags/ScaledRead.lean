module

public import OAI.NumberTheory.ShaFiniteness.Flags.Reading
public import OAI.NumberTheory.ShaFiniteness.Base

/-!
# Scaled readings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR ProbabilityTheory

variable (u : Param)

@[money_unfold] def Param.ratio := (Real.sqrt u.h)⁻¹

lemma Param.ratio_pos : 0 < u.ratio := by money

lemma Param.ratio_sq : u.ratio ^ 2 = u.h⁻¹ := by
  rw [Param.ratio, inv_pow, Real.sq_sqrt u.h_pos.le]

namespace Meter

variable {α β : Type*} {r : TapeBits → α} {s : TapeBits → β}
variable {X : Type*} [Flags X] (m : Meter X)

lemma size_dil_read_sq (hr : Balanced r) {c : ℝ} (hc : 0 ≤ c) :
    size (dil c (m.read r)) ^ 2 = rate X * (c ^ 2 * Real.log (Nat.card α)) := by
  rw [size_dil hc, mul_pow, m.size_read_sq hr, mul_left_comm]

lemma law_dil_read (hr : Balanced r) {c : ℝ} (hc : 0 ≤ c) :
    displ 0 (dil c (m.read r)) = ENNReal.ofReal (rate X) •
        gaussianReal 0 (c ^ 2 * Real.log (Nat.card α)).toNNReal := by
  obtain ⟨g, q, e⟩ := m.exists_read_reg hr
  rw [e, act, ← gateAct_dil, marginal_gateAct, ← m.dial_smul hc, m.dial_law,
    varianceBits_smul, q.variance]

/-- Normalized reading flag. -/
def f (m : Meter X) (u : Param) (r : TapeBits → α) : X :=
  dil u.ratio (m.read r)

lemma size_f_sq (hr : Balanced r) :
    size (m.f u r) ^ 2 = rate X * (Real.log (Nat.card α) / u.h) := by
  rw [f, m.size_dil_read_sq hr u.ratio_pos.le, u.ratio_sq, div_eq_inv_mul]

lemma law_f (hr : Balanced r) :
    displ 0 (m.f u r) = ENNReal.ofReal (rate X) •
        gaussianReal 0 (Real.log (Nat.card α) / u.h).toNNReal := by
  rw [f, m.law_dil_read hr u.ratio_pos.le, u.ratio_sq, div_eq_inv_mul]

@[simp] lemma len_f (r : TapeBits → α) : len (m.f u r) = 0 := by
  simp [f, len_dil u.ratio_pos.le]

lemma dist_f (r : TapeBits → α) (s : TapeBits → β) :
    dist (m.f u r) (m.f u s) = u.ratio * dist (m.read r) (m.read s) := by
  rw [f, f, dist_dil u.ratio_pos.le]

lemma dist_f_sq (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y → s x = s y) :
    dist (m.f u r) (m.f u s) ^ 2 =
      rate X * ((Real.log (Nat.card α) - Real.log (Nat.card β)) / u.h) := by
  rw [dist_f, mul_pow, m.dist_read_sq hr hs h, u.ratio_sq]
  ring

lemma pair_f (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y → s x = s y) :
    pair (m.f u r) (m.f u s) =
      rate X * (Real.log (Nat.card β) / u.h) := by
  rw [f, f, pair_dil_left u.ratio_pos.le, pair_dil_right u.ratio_pos.le, m.pair_read hr hs h,
    ← mul_assoc, ← sq, u.ratio_sq]
  ring

lemma ch_f (hr : Balanced r) {I : Set ℕ} (d : DependsOn r I) : m.Ch I (m.f u r) :=
  (m.ch_read hr d).dil _

lemma f_congr (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y ↔ s x = s y) : m.f u r = m.f u s :=
  congrArg _ (m.read_congr hr hs h)

lemma f_reg (q : Reg α) : m.f u q = dil u.ratio (m.dial (ones q.bits)) := by
  rw [f, m.read_reg]

lemma act_f (g : Gate) (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y ↔ s (g x) = s (g y)) :
    m.act g (m.f u r) = m.f u s := by
  rw [f, f, ← m.act_read g hr hs h, act, gateAct_dil]

lemma act_f_eq (hr : Balanced r) (g : Gate) :
    m.act g (m.f u r) = m.f u (fun w => r (g⁻¹ w)) :=
  m.act_f u g hr (hr.gate _) (by simp)

lemma f_prod (h : Balanced (fun w => (r w, s w))) :
    m.f u (fun w => (r w, s w)) = cadd (m.f u r) (m.f u s) := by
  rw [f, f, f, m.read_prod h, dil_cadd]

end Meter
end OAI.NumberTheory.ShaFiniteness
