/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Invoice
public import OAI.NumberTheory.RankCircuits.Collision.Encore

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


open Collision Ballet

local notation "obj" => z.main.X (q.slot ε)
local notation "body" => z.torque.body (q.slot ε) 0
local notation "τ" => z.main.G.res (z.torque.tax (q.slot ε))
local notation "roof" => z.torque.roof

namespace Cab
variable (F : Cab z) (χ : Window.Color)
local notation "U" => F.twist χ (q.slot ε)


include p

lemma twist_pole :
    (body).pole (body) (U).hom + (body).pole (body) (U).symm.hom ≤ₐ[D] 12 * (τ) := by
  rw [show (U).symm = U from inv_eq_of_mul_eq_one_right (F.twist_sq χ _)]
  have t : z.main.tax (s) ≤ z.torque.tax (s) := by
    rw [z.torque.tax_add]; trop only [p.site q,z.torque.extra_bounds]
  have h : ((body).pole (body) (U).hom).val ≤ₐ[z.main.u.v] 6*z.torque.tax (s) :=
    (F.twist_bill z.torque (by trop only [p.site q]) χ).2.trans
      (AlmostLE.of_le (mul_le_mul_of_nonneg_left t (by norm_num)))
  have u := h.add h
  rw [show 6*_ + _ = 12*z.torque.tax (s) by ring] at u
  have m : z.main.G.Mod (z.torque.tax (s)) := by trop only [p.site q]
  rw [← Scale.res_ofNat, ← Scale.res_mul (by trop only) m]
  rtrop only [u,m]

variable {R T X : (z.main.X (q.slot ε)).Flag} {w : ℝ}

lemma twist_penalty (r : R.Fits deskScale) (h : T.Nudged R (std w)) (hw : 0 < w) :
    Capped ((Ballet.fee (body) ε (U • T) - Ballet.fee (body) ε (U • R)) -
       (Ballet.fee (body) ε T - Ballet.fee (body) ε R))
      (w*12 * (overhead z * (q.blemish/q.vol))) := by
  have ws := std_strictMono hw
  have wi : 0 < ι w := (cast_lt ..).mpr hw
  have b := (body).dg_relative (body) (r.up (by trop only)) h (U) ws (by trop only)
  rw [Scale.res_std] at b
  have unit := z.main.volumeUnit_X («s»:=s) (by trop only [p.site q])
  simp only [Ballet.fee,Curve.Bundle.height,unit, ←sub_div, Flag.smul_eq]
  apply cash_tax p q (mul_pos hw (by norm_num)).le
  rw [cast_mul,cast_ofNat,mul_assoc]
  apply AlmostLE.trans _ ((twist_pole p q F χ).mul_left_nonneg wi.le (by rtrop only))
  rtrop only [b]

omit p in
lemma twist_stable (r : R.Fits deskScale) (x : X.Fits deskScale)
    (inv : deskScale.Tiny ((U • X).nd X).val) :
    (U • R).nd X ^ 2 =ₐ[D] R.nd X ^ 2 := by
  have r' : (U • R).Fits deskScale := r.map (U).cutMap
  have x' : (U • X).Fits deskScale := x.map (U).cutMap
  rw [show R.nd X = (U • R).nd (U • X) from ((U).nd_move ..).symm]
  exact (nd_stable (by trop only) r' x' (by rw [Flag.nd_self]; rtrop only) inv).symm

lemma twist_cost (r : R.Fits deskScale) (h : T.Nudged R (std w)) (hw : 0 < w)
    (x : X.Fits deskScale) (inv : deskScale.Tiny ((U • X).nd X).val)
    (m : ℝ) :
    Capped ((cost (body) ε m (U • T) X - cost (body) ε m (U • R) X) -
       (cost (body) ε m T X - cost (body) ε m R X))
      (w*12 * (overhead z * (q.blemish/q.vol))) := by
  have t := h.fits r (by trop only)
  have k : ι (m/2) ≼ₐ[D] 1 := by rtrop only
  have a := ((twist_stable q F χ r x inv).mul_left k)
  have b := ((twist_stable q F χ t x inv).mul_left k)
  apply (twist_penalty p q F χ r h hw).down
  unfold cost
  trop -triggers only [a,b,show 2 ≤ D by rtrop only]
