module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Fuel
public import OAI.NumberTheory.Langlands.Search.Fare
import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Yard.Slab
import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Beacon.BeaconFlight
import OAI.NumberTheory.Langlands.Search.Setup.Degrees

/-!
# Slot proxies and sharp spike prices
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Yard

open Restr Restr.Packet Fold Search Beacon Real Filter

variable {K P : GField} {r : Request K P} (y : Yard r)

def base {n : ℕ} (p : Cfg 0 n) :=
  y.W * (p.y0 * y.V) * y.b.D p

def error {n : ℕ} (p : Cfg 0 n) (c R : ℝ) :=
  c * K.d * (p.y0 * y.V)^2 * (R + R^8)

def reach (n : ℕ) :=
  (2000 : ℕ) * log (N n)

structure Safe {n : ℕ} (p : Cfg 0 n) (c R : ℝ) : Prop where
  large : Yard.floor r c ≤ R
  spike : Valid (y.b.D p) p.y0
  slip : y.slip R < den y.L * ((T 0 n : ℝ)⁻¹)^10
  enough : y.base p * (2*y.b.D p) + y.error p c R * 2 ≤ y.base p * tolerance n

lemma reach_top : Tendsto (fun w => reach (dawn.n w.2)) dawn.W.f atTop :=
  dawn.log_N_top.const_mul_atTop (by positivity)

lemma reach_deg : dawn.Deg (fun w => reach (dawn.n w.2)) 0 := by
  simp_rw [reach, Setup.log_N]
  exact ((dawn.degConst (by positivity)).mul
    (dawn.degB.mul (dawn.degConst (by positivity)))).adjust (by norm_num)

lemma reach_exp : dawn.Deg (fun w => exp (-reach (dawn.n w.2))) (-2000) := by
  refine (((dawn.degN.pow 2000).inv).adjust (by norm_num : _ = (-2000 : ℝ))).congr ?_
  refine .of_forall fun w => ?_
  dsimp only
  rw [exp_neg,reach,exp_nat_mul, exp_log (Nat.cast_pos.mpr (N_pos _))]

variable [OrbitLaw] {c : ℝ}

lemma safe (hc : 1 ≤ c) :
    ∀ᶠ w in dawn.W.f, y.Safe (dawn.cfg w) c (reach (dawn.n w.2)) := by
  have sl := ((dawn.degConst (add_pos y.pos (mul_pos (dpos K) y.vpos))).mul reach_exp).lt
    ((dawn.degConst y.den_pos).mul (dawn.degT.inv.pow 10)) (by rw [show dawn.g = 0 from rfl]; norm_num)
  have dw := dawn.degY0.mul (dawn.degConst y.vpos)
  have dd := (dawn.degConst y.A_pos).mul dawn.degδ
  have db := ((dawn.degConst y.pos).mul dw).mul dd
  have de := ((dawn.degConst (mul_pos (zero_lt_one.trans_le hc) (dpos K))).mul (dw.pow 2)).mul
    (reach_deg.add (reach_deg.pow 8))
  have en := ((db.mul (dawn.degTwo.mul dd)).add (de.mul dawn.degTwo)).le
    (db.mul (dawn.degN.rpow (-(1/100)))) (by norm_num)
  filter_upwards [sl,en,y.geometry.dawn_clear,
    reach_top.eventually (eventually_ge_atTop (Yard.floor r c))] with w hs he h hl
  exact ⟨hl,h.spike,hs,he⟩

variable {n : ℕ} {p : Cfg 0 n} {R : ℝ}

lemma sharp (hc : 1 ≤ c) (h : y.Safe p c R) (z X : ℝ) (hz : z ≤ X) :
    y.quote c (y.b.D p) p.y0 z R / 2 ≤
      den y.L * (p.m * (y.W * exp X) * (1+tolerance n)) := by
  let a := y.b.D p
  have ha : 0 < a := h.spike.pos
  have ha' : a ≤ 1/10 := h.spike.short
  have hb : 0 ≤ y.base p := mul_nonneg
    (mul_pos y.pos (mul_pos h.spike.u_pos y.vpos)).le ha.le
  have he : 0 ≤ y.error p c R := by
    have : 0 < R := zero_lt_one.trans_le (hc.trans (max_le_iff.mp h.large).1)
    unfold error; positivity
  have e : exp a ≤ 1+2*a :=
    (exp_bound_div_one_sub_of_interval ha.le (by linarith)).trans
      ((div_le_iff₀ (by linarith : 0 < 1-a)).mpr (by nlinarith))
  have q : (y.base p + y.error p c R) * exp a ≤ y.base p * (1+tolerance n) := by
    linarith only [mul_le_mul_of_nonneg_left e hb,
      mul_le_mul_of_nonneg_left (show exp a ≤ 2 by linarith) he, h.enough]
  rw [quote,add_comm z,exp_add, ← mul_assoc]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg q (exp_le_exp.mpr hz)
      (mul_nonneg (add_nonneg hb he) (exp_pos _).le) (exp_pos _).le) (by norm_num)).trans ?_
  rw [base,y.geometry.bump_size, ← y.coeff]
  exact le_of_eq (by ring)

lemma proxy (hp : y.s.Price c) (hc : 1 ≤ c) (h : y.Safe p c R) {ℓ u}
    (hv : Valid ℓ u) (g z) :
    ∃ x, Proxy 0 n (y.b.sig g z ℓ u) x ∧ x.Bounded ∧
      -y.deg.lovasz x ≤ ↑(y.quote c ℓ u z R / 2) := by
  refine paid_proxy y.den_pos (y.geometry.range hv _ _) h.slip ?_
  intro t ht
  have hv' : Valid ℓ ((1-t)*u) :=
    ⟨hv.pos,hv.short,mul_pos (sub_pos.mpr ht.2) hv.u_pos,
      (mul_le_of_le_one_left hv.u_pos.le (sub_le_self _ ht.1.le)).trans hv.u_le⟩
  obtain ⟨U,hU,hh⟩ := y.entry hp hc h.large hv' g z
  refine ⟨U,?_,hh.trans (EReal.coe_le_coe
    (y.quote_scale hc h.large _ _ _ ⟨sub_nonneg.mpr ht.2.le,sub_le_self _ ht.1.le⟩))⟩
  dsimp only [b]
  rw [(y.fits hv g z).ge y.law,ite_eq_right ht.1.not_ge, y.cell_scale _ _ _ hv.u_pos.le]
  exact hU

public theorem pricing (tr : ThresholdRule) : Pricing := by
  intro _ _ _ y c hp hc
  filter_upwards [y.safe hc] with w hw
  intro S _ _ _ E H hb
  constructor
  · intro ℓ u hv g z
    obtain ⟨x,hx,hb',hq⟩ := y.proxy hp hc hw hv g z
    exact hb.mobile tr hx hb' hq
  · intro g z
    obtain ⟨x,hx,hb',hq⟩ := y.proxy hp hc hw hw.spike g z
    exact ⟨x,hx,fun X hz => hb.fare tr hb' (hq.trans (EReal.coe_le_coe
      (y.sharp hc hw z X hz)))⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Yard
