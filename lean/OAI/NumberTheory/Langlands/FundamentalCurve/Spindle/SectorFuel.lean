module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Calorimeter
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.AdHeat
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Hinge
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.StripeValue

/-!
# Greedy energy computed on sectors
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
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]

namespace SectorFuel
variable {X : C} {s : Sheet S X} (hs : s.Valid)
variable {n : ℕ} (e : Fin n ≃ s.ι)

omit [LengthComplete C] in
lemma lined : (sectorSleeve hs e).Lined :=
  ⟨hs,hs.reg_greedy Booth.laws e⟩

private lemma hinge {Z} (hz : M.PSD Z) :
    Hinge (hs.greedy e) (fun i => s.sector (e i)) s.reg ((sectorSleeve hs e).d Z) where
  toGoodRaw := (lined hs e).good hz
  regular := (lined hs e).regular
  piece i := hs.reg_sector Booth.laws _
  inf_bot := hs.greedy_inf e
  hi := hs.greedy_hi e
  add i := by
    change M.eval (s.g _) _ = M.eval (s.g _) _ + M.eval (s.g _) _
    rw [hs.greedy_g Booth.laws,hs.g_sector Booth.laws,M.add_eval,LinearMap.add_apply]

lemma tension {Z} (hz : M.PSD Z) : (sectorSleeve hs e).tension Z = 0 := by
  let l := sectorSleeve hs e
  rw [Sleeve.tension_eq]
  refine Finset.sum_eq_zero fun i _ =>
    ((lined hs e).goodV hz i).fuel_zero (l.topV i Z) (fun x hx => sub_nonpos.mpr ?_)
  have h := hinge hs e hz
  obtain ⟨y,le,hy,r,v⟩ := h.project x hx
  have k := Booth.laws.sector_semistable s.r (e i) hy
    ((s.inc.push_mono le).trans (hs.push_sector _).le) hz
  rw [(lined hs e).board.rkPush] at k
  refine (v.trans k).trans_eq ?_
  change rk y * M.eval (s.mean (e i)) Z = M.eval (l.slope i) Z * rk x
  rw [r,mul_comm]
  by_cases hr : rk (s.sector (e i)) = 0
  · rw [show rk y = 0 from (rk_mono le).trans_eq hr |>.antisymm (rk_nonneg _), mul_zero,mul_zero]
  · have : l.slope i = s.mean (e i) := by
      change ((hs.greedy e).mass i)⁻¹ • (s.g ((hs.greedy e).hi i) - s.g _) = _
      rw [h.size,hs.greedy_g Booth.laws,add_sub_cancel_right,inv_smul_smul₀ hr]
    rw [this]

lemma thick : (sectorSleeve hs e).Thick :=
  (lined hs e).thicken fun x => by rw [tension hs e (M.psd_square x)]; simp

lemma sectors {H : S.Horizons} (pin : H.Pinned Booth.laws)
    {l : Sleeve S X} (h : l.Valid) (e : Fin n ≃ l.s.ι) :
    let d := sectorSleeve h.sheet e
    d.Valid ∧ ∀ Y, M.PSD Y → d.cool Y = 0 ∧ ∀ a, d.span Y a ≤ l.span Y a := by
  intro d
  refine ⟨(thick h.sheet e).valid h.pos, fun Y hy => ⟨?_,fun a => ?_⟩⟩
  · change (sectorSleeve h.sheet e).cool Y = _
    simp [Sleeve.cool,tension h.sheet e hy]
  · have he : d.fare Y a ≤ l.fare Y a :=
      le_of_eq (((hinge h.sheet e hy).shift a).fuel_eq.symm) |>.trans
        (l.F.fuel_le_chainFuel ((h.thick.toLined.good hy).shift a) h.regular)
    exact div_le_div_of_nonneg_right (ENNReal.toReal_mono
      (h.thick.toLined.fare_ne_top hy (h.thick.safe_V pin hy) a) he) h.pos.le

end SectorFuel

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
