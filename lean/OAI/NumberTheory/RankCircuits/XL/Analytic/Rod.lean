module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Still
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Pencil

/-!
# Rods between cusps in levels three and four

A rod with distinct ends is a bright coordinate with a simple
pole at the first end and simple zero at the last. We also track
the vertical unit condition at primes not dividing this level.

* A first rod from Weierstrass coordinates
* Path products to get any ends
* Rigidity by pole cancellation

For labeling cusps we use integral special linear matrices.
γ designates the place (on the given level) where one measures x by
applying γ on the left and then taking the value at infinity.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

open ModularGroup

structure Rod (b : ℕ) (γ δ : SG) (x : X) : Prop extends Bright x where
  mem {K} (hK : HasRoots K b) : x ∈ fiber b K
  profile (u : SG) :
    far (sgAct u x) = charge b (u*γ⁻¹) / charge b (u*δ⁻¹)
  gauss_turn {v q} (hv : Reduces v q) (hq : ¬ q.val ∣ b) (u : SG) :
    gaussV v (sgAct u x) = 1

structure Bar (b : ℕ) (γ δ : SG) (x : X) : Prop extends Rod b γ δ x where
  separates : ¬ Still b (γ*δ⁻¹)

variable {b : ℕ} {γ δ η : SG} {x y : X}

namespace Rod

lemma full (h : Rod b γ δ x) : x ∈ full b := (h.mem (HasRoots.top _)).1

lemma mul (h : Rod b γ δ x) (h' : Rod b δ η y) : Rod b γ η (x*y) where
  toBright := h.toBright.mul h'.toBright
  mem hK := mul_mem (h.mem hK) (h'.mem hK)
  profile u := by
    rw [map_mul,map_mul,h.profile,h'.profile,
      div_mul_div_cancel₀ (charge_pos ..).ne']
  gauss_turn hv hq u := by
    rw [map_mul,map_mul,h.gauss_turn hv hq,h'.gauss_turn hv hq,mul_one]

lemma inv (h : Rod b γ δ x) : Rod b δ γ x⁻¹ where
  toBright := h.toBright.inv
  mem hK := inv_mem (h.mem hK)
  profile u := by rw [map_inv₀,map_inv₀,h.profile,inv_div]
  gauss_turn hv hq u := by rw [map_inv₀,map_inv₀,h.gauss_turn hv hq,inv_one]

lemma one (h : Still b δ) : Rod b 1 δ 1 where
  toBright := .one
  mem _ := one_mem _
  profile u := by
    have e : charge b (u * δ⁻¹) = charge b u := by rw [charge,flag_right h.inv,charge]
    rw [map_one,map_one,e,inv_one,mul_one,div_self (charge_pos ..).ne']
  gauss_turn _ _ u := by rw [map_one,map_one]

lemma gauss_id (h : Rod b γ δ x) {v q} (hv : Reduces v q) (hq : ¬ q.val ∣ b) :
    gaussV v x = 1 := by simpa only [sgAct_one] using h.gauss_turn hv hq 1

lemma rotate [Weighted] [NeZero b] (h : Rod b γ δ x) (v : SG) :
    Rod b (γ * v⁻¹) (δ * v⁻¹) (sgAct v x) where
  toBright := h.toBright.rotate _
  mem hK := sgAct_fiber hK (h.mem hK) _
  profile u := by
    rw [← sgAct_mul,h.profile,mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc,← mul_assoc]
  gauss_turn hv hq u := by rw [← sgAct_mul,h.gauss_turn hv hq]

end Rod

variable [Weighted]

lemma bar_haupt (hb : Pedestal b) : Bar b 1 S (haupt b) := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  rw [haupt,stopDelta_eq]
  change Bar _ _ _ (ratio (both b) (east b) (both b) (north b))
  have h := apart_east hb.large
  have d := apart_north hb.large
  refine { toBright := bright_ratio h d
           mem := fun hK => ratio_mem hK h.left h.right d
           profile := fun u => ?_
           gauss_turn := fun hv hq u => ?_
           separates := ?_ }
  · rw [sg_ratio u h.left h.right d,far_ratio (h.rotate _) (d.rotate _), inv_one,mul_one,
      div_eq_div_iff (pow_ne_zero _ (ne_of_gt (zero_lt_one.trans (notch_gt b))))
        (charge_pos ..).ne',
      charge,charge,mul_comm (notch b ^ flag b u),← pow_add,← pow_add]
    rw [(span_profile hb u).symm]
  · rw [sg_ratio u h.left h.right d]
    exact ((h.rotate _).tame hq).gauss ((d.rotate _).tame hq) hv
  · rw [one_mul, Still.inv_iff]
    exact Still.not_s hb

lemma any_rod (hb : Pedestal b) (γ δ : SG) : ∃ x, Rod b γ δ x := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  suffices h : ∀ g : SG, ∃ x, Rod b 1 g x by
    obtain ⟨x,hx⟩ := h γ
    obtain ⟨y,hy⟩ := h δ
    exact ⟨_, hx.inv.mul hy⟩
  intro g
  have gen : g ∈ Subgroup.closure {S,T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    exact Subgroup.mem_top g
  induction gen using Subgroup.closure_induction with
  | mem x h =>
    rcases h with rfl | rfl
    · exact ⟨_, (bar_haupt hb).toRod⟩
    · exact ⟨_, Rod.one Still.t⟩
  | one => exact ⟨_, Rod.one Still.one⟩
  | mul g h _ _ ig ih =>
    obtain ⟨x,hx⟩ := ig
    obtain ⟨y,hy⟩ := ih
    have hr := hx.rotate h⁻¹
    rw [inv_inv,one_mul] at hr
    exact ⟨_, hy.mul hr⟩
  | inv g _ ig =>
    obtain ⟨x,hx⟩ := ig
    have hr := hx.rotate g
    rw [one_mul,mul_inv_cancel] at hr
    exact ⟨_, hr.inv⟩

lemma any_bar (hb : Pedestal b) (h : ¬ Still b (γ * δ⁻¹)) :
    ∃ x, Bar b γ δ x :=
  (any_rod hb γ δ).imp fun _ hx => ⟨hx,h⟩

namespace Bar

omit [Weighted] in section

lemma inv (h : Bar b γ δ x) : Bar b δ γ x⁻¹ :=
  ⟨h.toRod.inv,
    by simpa only [mul_inv_rev,inv_inv] using Still.inv_iff.not.mpr h.separates⟩

lemma pole (h : Bar b γ δ x) : far (sgAct γ x) = notch b := by
  rw [h.profile,mul_inv_cancel,Still.one.charge_eq,charge_one h.separates,div_one]

lemma zero (h : Bar b γ δ x) : far (sgAct δ x) = (notch b)⁻¹ := by
  rw [← h.inv.pole,map_inv₀,map_inv₀,inv_inv]

lemma le [NeZero b] (h : Bar b γ δ x) {u} (hu : ¬ Still b (u*γ⁻¹)) :
    far (sgAct u x) ≤ 1 := by
  rw [h.profile,charge_one hu,div_le_one (charge_pos ..)]
  exact charge_ge _

lemma zero_lt [NeZero b] (h : Bar b γ δ x) : far (sgAct δ x) < 1 :=
  h.zero.trans_lt (inv_lt_one_of_one_lt₀ (notch_gt _))

lemma meets [NeZero b] (h : Bar b γ δ x) {u} (hu : far (sgAct u x) < 1) :
    Still b (u*δ⁻¹) := by
  by_contra hz
  rw [h.profile,charge_one hz,div_one] at hu
  exact hu.not_ge (charge_ge _)

end

lemma rotate [NeZero b] (h : Bar b γ δ x) (v : SG) :
    Bar b (γ * v⁻¹) (δ * v⁻¹) (sgAct v x) :=
  ⟨h.toRod.rotate v, by rw [mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right]; exact h.separates⟩

lemma only (h : Bar b γ δ x) (hb : Pedestal b) {w} (hw : XPlace w) (hp : 1 < w x) :
    Agree (full b) w (turn far γ) := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  have hc : Cusp w := by
    by_contra hc
    exact hp.ne' (h.inside hw hc)
  obtain ⟨u,e⟩ := agree_cusp b hw hc
  have s : Still b (u*γ⁻¹) := by
    by_contra no
    exact hp.not_ge ((e h.full).mpr (h.le no))
  intro y hy
  have f := s.preserves hb (sgAct_full hy γ)
  rw [← sgAct_mul,inv_mul_cancel_right] at f
  rw [e hy,turn_apply,f,turn_apply]

lemma coordinate (h : Bar b γ δ x) (hb : Pedestal b) : Coordinate b x := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  have r := h.rotate γ
  rw [mul_inv_cancel] at r
  exact coordinate_by_rotation h.full ⟨r.full,h.pole,
    fun w hw hp => turn_one far ▸ r.only hb hw hp⟩

end Bar

omit [Weighted] in
lemma sg_const (u : SG) (c : ℂ) :
    sgAct u (constX c) = constX c := ratAct_const _ _

lemma Rod.lead_unit (h : Rod b γ δ x) {v q} (hv : Reduces v q) (hq : ¬ q.val ∣ b) :
    v (wickLead x) = 1 := by rw [← h.gauss hv.nonarch,h.gauss_id hv hq]

lemma Rod.lead (h : Rod b γ δ x) (u : SG) : Rod b u u (constX (wickLead x)) := by
  have n := (map_ne_zero wickLead).mpr h.ne
  exact
    { toBright := .const n
      mem := fun hK => constX_mem_fiber.mpr (wickLead_mem (h.mem hK).2)
      profile := fun v => by rw [sg_const,far_const n,div_self (charge_pos ..).ne']
      gauss_turn := fun hv hq v => by rw [sg_const,gauss_const hv.nonarch,h.lead_unit hv hq] }

namespace Bar

omit [Weighted] in
lemma multiply (h : Bar b γ δ x) (h' : Rod b γ γ y) :
    Bar b γ δ (y*x) := ⟨h'.mul h.toRod, h.separates⟩

lemma diff_const (h : Bar b γ δ x) (h' : Bar b γ η y)
    (hb : Pedestal b) (hf : turn far γ (x-y) < notch b) :
    ∃ c, x - y = constX c := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  have m := sub_mem h.full h'.full
  have f := far_step (sgAct_full m γ) 0 (by rwa [pow_one])
  rw [pow_zero] at f
  apply constant
  intro w hw
  rcases le_or_gt (w x) 1 with wx|wx
  · rcases le_or_gt (w y) 1 with wy|wy
    · rw [sub_eq_add_neg]
      exact (hw.nonarch ..).trans (max_le wx (by rw [w.map_neg]; exact wy))
    exact ((h'.only hb hw wy) m).mpr f
  exact ((h.only hb hw wx) m).mpr f

lemma shift (h : Bar b γ δ x) (hb : Pedestal b) (hη : ¬ Still b (γ*η⁻¹)) :
    ∃ c, Bar b γ η (x - constX c) := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  obtain ⟨y,h'⟩ := any_bar hb hη
  let r := y⁻¹*x
  have u : far (sgAct γ r) = 1 := by
    rw [show r = y⁻¹*x from rfl, map_mul,map_inv₀,map_mul,map_inv₀,
      h'.pole,h.pole,notch,inv_mul_cancel₀ (Real.exp_ne_zero _)]
  let z := constX (wickLead (sgAct γ r))
  have hz : Bar b γ η (z*y) :=
    h'.multiply (((h'.toRod.inv.mul h.toRod).rotate γ).lead γ)
  have f : turn far γ (x-z*y) < notch b := by
    have e : x = r*y := by rw [show r = y⁻¹*x from rfl,mul_comm,mul_inv_cancel_left₀ h'.ne]
    rw [e,← sub_mul,turn_apply,map_mul,map_mul,h'.pole,map_sub,
      show sgAct γ z = z from sg_const ..]
    exact mul_lt_of_lt_one_left (Real.exp_pos _) (wickLead_res u)
  obtain ⟨c,hc⟩ := h.diff_const hz hb f
  exact ⟨c, by rwa [← hc, sub_sub_cancel]⟩

end Bar

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
