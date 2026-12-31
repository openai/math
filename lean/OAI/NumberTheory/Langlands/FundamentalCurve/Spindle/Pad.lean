module

import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Positive

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Bloom
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Pad.PadRates
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Splice
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.StripeProduct

/-!
# Amplifies clouds
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]

open scoped ENNReal
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
variable {X : C}

namespace Sleeve
variable (l : Sleeve S X)

set_option backward.isDefEq.respectTransparency.types false in
omit [LengthComplete C] in
lemma mass_amp (Y : N) (i) :
    (l.amp Y).F.mass i = l.F.mass i * len N Y := by
  simp only [FlagChain.mass, amp, FlagChain.hi_map, FlagChain.lo_map, sizeTensor, Sb.rk_top,
    Pad.len_amp, sub_mul]

omit [LengthComplete C] in
lemma prob_amp {Y} (hy : 0 < len N Y) (i) : (l.amp Y).prob i = l.prob i := by
  rw [prob,mass_amp,len_tObj,Pad.len_amp,mul_div_mul_right _ _ hy.ne']; rfl

namespace Valid
variable {l : Sleeve S X} (h : l.Valid) {Y : N} (hy : 0 < len N Y)
include h hy

lemma plate_amp (i) :
    (l.amp Y).plate i = l.plate i := by
  erw [plate,h.sheet.sectorAmp,sizeTensor,Sb.rk_top,len_tObj,Pad.len_amp,
    mul_div_mul_right _ _ hy.ne']
  rfl

lemma slope_amp (i) :
    (l.amp Y).slope i = l.slope i := by
  rw [slope,slope,mass_amp,mul_comm,mul_inv_rev,mul_smul]
  erw [Pad.tensor_fee Y h.board (h.hi i), Pad.tensor_fee Y h.board (h.lo i), ← smul_sub,
    inv_smul_smul₀ hy.ne']
  rfl

lemma mean_amp :
    (l.amp Y).mean = l.mean := by
  rw [mean,mean,len_tObj,Pad.len_amp,mul_comm,mul_inv_rev,mul_smul,← Sb.top_tensor_top]
  erw [Pad.tensor_fee Y h.board h.board.top,inv_smul_smul₀ hy.ne']
  rfl

lemma labels_amp {p g} (hg : l.Labels p g) : (l.amp Y).Labels p g := by
  intro i hi x
  rw [h.slope_amp hy,h.mean_amp hy]
  rw [mass_amp,mul_ne_zero_iff] at hi
  exact hg i hi.1 x

lemma error_amp (p x y) :
    (l.amp Y).error p x y = l.error p x y := by
  simp only [error, sectorCost, h.plate_amp hy, h.slope_amp hy, prob_amp _ hy]; rfl

lemma width_amp {Z : M.Sq l.s.slot} (hz : M.PSD Z) :
    (l.amp Y).width Z = l.width Z * ENNReal.ofReal (len N Y) := by
  unfold width FlagChain.chainFuel
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ =>
    (Pad.rate Y h.board (h.lo i) (h.hi i) (l.F.le i) h.sheet.inhabited hz).fuel hy.le

lemma tension_amp {Z : M.Sq l.s.slot} (hz : M.PSD Z) :
    (l.amp Y).tension Z = l.tension Z * ENNReal.ofReal (len N Y) := by
  simp only [tension,h.slope_amp hy]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ =>
    ((Pad.rate Y h.board (h.lo i) (h.hi i) (l.F.le i) h.sheet.inhabited hz).shift
      (M.eval (l.slope i) Z)).fuel hy.le

lemma amp : (l.amp Y).Valid where
  sheet := h.sheet.amp _
  pos := by rw [len_tObj,Pad.len_amp]; exact mul_pos h.pos hy
  regular k := Pad.tensor_reg Y (h.regular k)
  finite := by
    obtain ⟨Z,hz,hf⟩ := h.finite
    exact ⟨Z,hz,by rw [h.width_amp hy hz.psd]; exact ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top⟩

end Valid
end Sleeve

open Filter Topology

lemma pad_cloud {I J Λ : Type} {U : UFrame I} {x : I → C} {r : Negative S x Λ}
    {τ} (h : Cloud U r τ) (V : UFrame J) (f : J → I) (Y : J → N)
    (hf : Tendsto f V.f U.f) (hk : ∀ j, len C (x (f j)) * len N (Y j) = 1) :
    IsCloud V (r.pad f Y) τ := by
  obtain ⟨p,g,d⟩ := h
  have hy (j) : 0 < len N (Y j) :=
    pos_of_mul_pos_right ((hk j).symm ▸ zero_lt_one) (d.valid _).pos.le
  have ex (j) (a) :
      (r.tray (f j)).expect a = ((r.pad f Y).tray j).expect a := by
    simp only [Sleeve.expect, Negative.pad, Sleeve.prob_amp _ (hy j)]
    rfl
  refine ⟨fun j => by rw [len_tObj, Pad.len_amp, hk],
    fun j => p (f j), fun j => g (f j), ?_⟩
  exact {
    valid := fun j => (d.valid _).amp (hy j)
    symm := d.symm
    mean := fun i => ((d.mean i).comp hf).congr fun j => ex j _
    dt := (d.dt.comp hf).congr fun j => ex j _
    labels := fun j => (d.valid _).labels_amp (hy j) (d.labels _)
    e := fun y z => ((d.e y z).comp hf).congr fun j =>
      ((d.valid _).error_amp (hy j) _ _ _).symm
    v := fun y => ((d.v y).comp hf).congr fun j => by
      have z : M.PSD (slotSq M (p (f j)) y) := M.psd_square _
      erw [(d.valid _).tension_amp (hy j) z, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (hy j).le, len_tObj, Pad.len_amp, mul_div_mul_right _ _ (hy j).ne']
      rfl
    fourth := d.fourth.imp fun _ hb =>
      (hf.eventually hb).mono fun j h i => by rw [← ex]; exact h i
    cross := fun y z => ((d.cross y z).comp hf).congr fun j => ex j _ }

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
