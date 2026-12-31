module
import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Pocket
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Positive
import OAI.NumberTheory.Langlands.FuelAlgebra
import OAI.NumberTheory.Langlands.FuelShift

/-! Sleeves in a pocket. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open scoped Ac
open Var Spindle
set_option autoImplicit false

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel N] [Tensor C] [Abel C]
variable [Measured N] [Measured C] [TensorMeasured C]
variable {S : Stage M N C}


namespace Pocket
open scoped ENNReal

private lemma cell {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {p : L → Prop} {d : L → ℝ} {x y} (h : x ≤ y) {s : ℝ}
    (hd : ∀ a, p a → d a ≤ rk a * s)
    (hx : p x ∧ d x = rk x * s) (hy : p y ∧ d y = rk y * s) :
    cellFuel p d h ≠ ∞ := by
  let g (z : RankIcc h) := d z.val - d x - s * rk z
  have le (z : RankIcc h) (hz : p z.val) : g z ≤ 0 := by
    unfold g; rw [hx.2,RankIcc.rk_eq]
    linarith [hd _ hz]
  have t : g ⊤ = 0 := by
    unfold g; rw [RankIcc.rk_eq,RankIcc.val_top,hy.2,hx.2]; ring
  have r : IsRaw (fun z => p z.val) g :=
    ⟨hx.1,hy.1,by simp [g],0,le⟩
  rw [cellFuel, show (fun z : RankIcc h => d z.val - d x) =
    (fun z => g z + s * rk z) by ext; simp [g]]
  rw [← EReal.coe_ennreal_ne_coe_ennreal_iff,r.fuel_shift,r.fuel_zero t le,
    EReal.coe_ennreal_zero,zero_add,EReal.coe_ennreal_top]
  exact EReal.coe_ne_top _


variable [LengthComplete C] (p : Pocket S)
variable {E : N}

private lemma flag (h : S.Laws) (pos : 0 < len N E)
    {n} (F : FlagChain (Sb (p.load E)) n)
    (hf : ∀ k, ∃ U : Sb E, p.load.sub U = F.cut k) :
    (Sleeve.mk (p.page E) n F).Valid := by
  classical
  let r := p.page E
  let v := p.valid E
  let l := Sleeve.mk (p.page E) n F
  let Y : M.Sq r.slot := 1
  have hp : M.PD Y := M.pd_one
  have endpts k : r.reg (F.cut k) ∧
      l.d Y (F.cut k) = rk (F.cut k) * M.eval (r.mean ()) Y := by
    obtain ⟨U,hU⟩ := hf k
    have he : v.band () U = F.cut k := by
      rw [Sheet.Valid.band,p.exit_eq]
      exact (Mor.aid_push _).trans hU
    rw [←he]
    refine ⟨v.reg_band h ..,?_⟩
    change M.eval ((p.page E).g _) _ = _
    rw [v.g_band h,M.smul_eval]
    rfl
  refine ⟨v,((p.scales h).len_mul _).symm ▸ mul_pos p.ample pos, fun k => (endpts k).1, Y,hp,?_⟩

  change F.chainFuel r.reg (l.d Y) ≠ ∞
  refine ENNReal.sum_ne_top.mpr (fun i _ =>
    cell (F.le i) ?_ (endpts _) (endpts _))
  intro a ha
  have hsec : r.inc.push a ≤ S.sector r.r () :=
    (r.inc.push_le_range a).trans_eq (r.range_hem ())
  have := h.sector_semistable r.r () ha hsec hp.psd
  rw [show rk (r.inc.push a) = rk a from (len C).sb_push_monic v.monic a] at this
  exact this


lemma one (h : S.Laws) (pos : 0 < len N E) :
    (Sleeve.mk (p.page E) _ FlagChain.one).Valid := by
  refine p.flag h pos _ (fun i => ?_)
  fin_cases i
  · exact ⟨_,p.load.sub_bot⟩
  · exact ⟨_,p.load.sub_top⟩

lemma two (h : S.Laws) (pos : 0 < len N E) {Y : N} (u : Mor Y E) :
    (Sleeve.mk (p.page E) _ (FlagChain.two (p.load.map u).range)).Valid := by
  refine p.flag h pos _ (fun i => ?_)
  fin_cases i
  · exact ⟨_,p.load.sub_bot⟩
  · exact ⟨_,(p.scales h).exact.sub_range u⟩
  · exact ⟨_,p.load.sub_top⟩

end Pocket

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
