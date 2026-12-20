/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Dialer

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open ScaleSeq St SQ

variable {ε : ℝˢ} (p : Pace ε) (q : Strip)
local notation "ι" => z.main.G.ofReal
local notation "s" => q.slot ε
local notation "e" => z.main.G.res ε
local notation "μ" => z.main.G.res (Slot.mu (q.slot ε))
local notation "D" => z.main.G.res deskScale.v


/-- Station multiplier. -/
def overhead (z : Archive) := sts z.torque.K + 1

lemma over_bounds (z : Archive) : 1 ≤ overhead z ∧ z.torque.K ≤ std (overhead z) := by
  have h := z.torque.K_bounds
  have t : HasSt z.torque.K (sts z.torque.K) := has_sts h.2
  constructor
  · unfold overhead; shadow_part ℝˢ [t]; trop only [h]
  · unfold overhead
    rw [show std (sts z.torque.K+1) = std (sts z.torque.K) + 1 by
      generalize sts z.torque.K = a; standardize; rfl]
    trop only [t]

include p

lemma tax_cell (z : Archive) : z.torque.tax (s) ≤ std (overhead z * q.blemish) * ε^2 := by
  rw [Fixture.tax,q.slot_self p.1,std_mul,mul_comm (ε^2),← mul_assoc]
  have h : (0:ℝˢ) < std q.blemish := std_strictMono q.blemish_pos
  gcongr; exact (over_bounds z).2

lemma token_ineq (z : Archive) :
    z.torque.tax (s) ≤ std (overhead z * (q.blemish/q.vol)) * ((s).mu * ε) := by
  rw [q.slot_mu p.1]
  refine (tax_cell p q z).trans_eq ?_
  have h := q.vol_pos
  generalize overhead z = a
  standardize
  field_simp

omit [PlaceAPI] in
lemma denomination :
    0 < μ ∧ 0 < e ∧ (μ) ≼ₐ[D] 1 ∧ 1 ≼ₐ[D] μ ∧ (e) ≼ₐ[D] 1 ∧ 1 ≼ₐ[D] e := by
  rtrop only [p,p.site q]

lemma token :
    z.main.G.res (z.torque.tax (s)) ≤ ι (overhead z * (q.blemish/q.vol)) * (μ * e) := by
  have m : z.main.G.Mod (z.torque.tax (s)) := by trop only [p.site q]
  have a : z.main.G.Mod (s).mu := by trop only [p.site q]
  have b : z.main.G.Mod ε := by trop only [p]
  rw [← Scale.res_mul a b,←Scale.res_std,←Scale.res_mul (by trop only) (a.mul b)]
  rtrop only [token_ineq p q z,m,a.mul b]

lemma cash_tax {x : z.main.G.R} {w : ℝ} (hw : 0 ≤ w)
    (h : x ≤ₐ[D] ι w * z.main.G.res (z.torque.tax (s))) :
    Capped (x / μ / e) (w * (overhead z * (q.blemish/q.vol))) := by
  let u := overhead z * (q.blemish/q.vol)
  have t : x ≤ₐ[D] ι w * (ι u * (μ * e)) :=
    h.trans (AlmostLE.of_le (mul_le_mul_of_nonneg_left (token (z:=z) p q)
      ((cast_le ..).mpr hw)))
  rw [← mul_assoc,←cast_mul] at t
  have m := denomination (z:=z) p q
  have n := (mul_pos m.1 m.2.1).ne'
  have k := t.mul_right_nonneg (z:=(μ * e)⁻¹) (by trop only [m]) (by rtrop only [m])
  rw [mul_inv_cancel_right₀ n, ←div_eq_mul_inv, ←div_div] at k
  change x / μ / e ≤ₐ[2] ι (w*u)
  rtrop only [k]
