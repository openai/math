module
public import OAI.NumberTheory.ShaFiniteness.Gauge.Buckets
public import OAI.NumberTheory.ShaFiniteness.Gauge.Ramp
public import OAI.NumberTheory.ShaFiniteness.Gauge.Short
public import OAI.NumberTheory.ShaFiniteness.Gauge.Gain
public import OAI.NumberTheory.ShaFiniteness.Fee.Nonneg

/-!
# Gauge conditions and budget comparison
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open Filter OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

open Pas Gauge Ramp
variable {D : Script}

namespace Gauge.Ramp
variable {g : Gauge D} (r : g.Ramp)

def delta := 2 * slack D * r.slot.t

def wider := Fee.shorten r.delta ∘ r.thinner

def bands := icomp (bucket r.N g.J) (hpGet g.port)

theorem even_bands (h : r.Eligible) : Cabinet.Even r.bands := by
  intro i j
  obtain ⟨π,hπ,_⟩ := Op.perm_bucket (K := D.K) (G := Gate) g.port h.dvd i j
  exact ⟨π,hπ⟩

theorem delta_pos : 0 < r.delta :=
  mul_pos (mul_pos (by norm_num) (slack_pos D)) r.slot.t_pos

theorem fits_slot (h : r.Eligible) : r.slot.t ≤ sts ((g.J : ℝˢ) / D.n) := by
  have hn : 0 < (D.n : ℝˢ) := Op.cast_pos (Fits.large D.S)
  have l : std r.slot.t ≤ ((g.J : ℝˢ) / D.n) := by
    rw [le_div_iff₀ hn, mul_comm]
    have a := h.padding
    unfold order at a
    standardize with a
    apply (Nat.le_ceil _).trans
    exact_mod_cast (le_trans (Nat.le_mul_of_pos_left _ (by decide)) a)
  exact ((HasSt.of_std _).le (has_sts (by trop [g.fits]))).mpr (.of_le l)

end Gauge.Ramp

namespace CoreStamp
variable {s : Stamp} (h : CoreStamp s)
include h

theorem width : s.width ≤ s.t := by
  rw [OAI.NumberTheory.RankCircuits.Square.Stamp.width, h.2]
  linarith [s.t_pos]

theorem nu : s.nu ≤ 1 := by
  rw [←s.rate_mul]
  exact (mul_le_mul s.rate_le_inv_a (h.width.trans_eq h.1.symm) s.width_pos.le
    (inv_pos.mpr s.pos).le).trans_eq (inv_mul_cancel₀ s.pos.ne')

end CoreStamp

namespace Square
variable (S : Square D)

/-- Uniform ordinary bounds including all thinner orders. -/
def ThinBound (C : ℝ) : Prop :=
  ∀ {s : Stamp}, CoreStamp s → ∀ t : S.menu, t.val.Thin s → S.ordinary t ≤ C * s.t

def Forward {g : Gauge D} (r : g.Ramp) (h : g.OK) (hs : r.slot ∈ S.menu) : Prop :=
  let s : S.menu := ⟨_,hs⟩
  (S.slot s).gain (S.shrink s (r.probe h)) (S.probe s (r.probe h)) ≤
    (S.slot s).gain (S.slot s).base (S.web s r.bands r.wider)

variable (hm : S.menu = ⊤)
include hm

theorem entry {C : ℝ} (hC : 0 ≤ C) (hb : S.ThinBound C) {g : Gauge D}
    (r : g.Ramp) (hr : r.Eligible) (hs : r.slot ∈ S.menu) :
    let s : S.menu := ⟨_,hs⟩;
    -((C+1) * r.slot.t) ≤ ((S.slot s).can s.val.width).price (S.web s r.bands r.thinner) := by
  intro s
  apply S.price_web_lb s _ _ (r.even_bands hr)
  intro i
  cases he : r.thinner i with
  | none =>
    rw [S.suffix_none]
    exact le_trans (neg_nonpos.mpr (mul_nonneg (by linarith) r.slot.t_pos.le))
      (S.ordinary_nonneg s)
  | some v =>
    let t : S.menu := ⟨v, hm.symm ▸ Menu.mem_top _⟩
    have h : t.val.Thin s.val := r.thin i v he
    apply le_trans _ (S.price_suffix h)
    have nu : t.val.nu ≤ 1 := by
      rw [←t.val.rate_mul, h.rate]
      exact (mul_le_mul_of_nonneg_left h.width_le s.val.rate_pos.le).trans
        ((s.val.rate_mul).le.trans hr.core.nu)
    rw [neg_le_neg_iff, add_mul]
    exact add_le_add (hb hr.core t h)
      ((mul_comm _ _).le.trans (mul_le_mul nu hr.core.width s.val.width_pos.le zero_le_one))

theorem drift {g : Gauge D} (r : g.Ramp) (hr : r.Eligible) (hs : r.slot ∈ S.menu) :
    let s : S.menu := ⟨_,hs⟩
    (S.slot s).gain (S.slot s).base (S.web s r.bands r.wider) -
      (S.slot s).gain (S.slot s).base (S.web s r.bands r.thinner) ≤ 12 * r.slot.t := by
  intro s
  obtain ⟨le,d⟩ := S.web_shorten hm s r.bands r.delta_pos.le r.thin
  apply ((S.slot s).gain_sub_le le).trans
  have b : 6 * s.val.t * rdLog D.K / s.val.a = 6 * rdLog D.K := by
    have e : s.val.a = s.val.t := hr.core.1
    rw [e]
    field_simp [s.val.t_pos.ne']
  rw [b]
  have hz := rdLog_nonneg D.K
  apply (mul_le_mul_of_nonneg_right d (show 0 ≤ 6 * rdLog D.K by positivity)).trans
  rw [delta, slack, show s.val.ell = _ from hr.core.2]
  field_simp
  nlinarith [r.slot.t_pos]

theorem opening {C : ℝ} (hC : 0 ≤ C) (hb : S.ThinBound C)
    (hf : ∀ (g : Gauge D) h (r : g.Ramp) hs, r.Eligible → S.Forward r h hs) :
    Opening (2*C + 32) D S.fee := by
  have ok (s) : s ∈ S.menu := hm.symm ▸ Menu.mem_top _
  constructor
  · intro t ht
    let s : S.menu := ⟨t,ok t⟩
    rw [S.fee_ordinary s]
    exact (hb ht s (.refl t)).trans (mul_le_mul_of_nonneg_right (by linarith) t.t_pos.le)
  intro g h r hr
  let s : S.menu := ⟨_,ok r.slot⟩
  let p := r.probe h
  let j := sts ((g.J : ℝˢ) / D.n)
  have hv : Fee.Valid S.menu (r.fee h) := hm.symm ▸ r.valid_top h
  change S.fee ⟨s.val,some p⟩ ≤ _ * j
  rw [S.fee_extra hv, Cabinet.extra]
  have hj : r.slot.t ≤ j := r.fits_slot hr
  have hz : 0 ≤ 2*j := by linarith [r.slot.t_pos]
  have low := S.probe_sep_lb s p s.val.width hz h.cost
  rw [S.price_gain s p (S.good_probe s p), (S.slot s).price_gain_can (S.good_web s p.block p.thinner),
    Plate.capacity, S.slot_vol, s.val.rate_mul] at low
  have bound : 2*j * s.val.nu ≤ 2*j := mul_le_of_le_one_right hz hr.core.nu
  have e := S.entry hm hC hb r hr s.prop
  have d := S.drift hm r hr s.prop
  have fw := hf g h r s.prop hr
  have o := hb hr.core s (.refl r.slot)
  unfold Forward at fw
  rw [show S.web s p.block p.thinner = S.web s r.bands r.thinner from rfl] at low
  linarith only [low,bound,e,d,fw,o,hj,hz,mul_le_mul_of_nonneg_left hj hC]

end Square
end OAI.NumberTheory.ShaFiniteness
