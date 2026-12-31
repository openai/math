module

public import OAI.NumberTheory.Langlands.FRep.GeomBasic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split.Support
public import OAI.NumberTheory.Langlands.RingModel
import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split.Criterion
import OAI.NumberTheory.Langlands.FRep.PeriodBasic
import OAI.NumberTheory.Langlands.DeRhamPeriodDimensions
import OAI.NumberTheory.Langlands.PeriodCoeff

/-! Base changing the input to QpBar. -/

public section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split

open ArithmeticGeometry.Langlands

open FRep

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  (V : ZpMatRep ℓ (AbsGal ℚ) ι)

lemma unram_iff (v : FinPlace ℚ) :
    V.barRep.UnramifiedAt v ↔ V.qpRep.UnramifiedAt v :=
  V.baseChange_qpRep_iso.unramifiedAt_iff.symm.trans (unramifiedAt_baseChange_iff _)

variable [PeriodRings] [GeoAPI] [PeriodRingModel]

lemma bar
    (hc : Continuous V) (hr : V.qpRep.FinitelyRamified)
    (hdR : ∀ (v : FinPlace ℚ) (e : (resChar v.Comp).val = ℓ),
      (V.qpRep.loc v).DRAdmissible (pGal v.Comp ℓ e) ∧
      (V.qpRep.loc v).DdRFil (pGal v.Comp ℓ e) 1 = ⊥) :
    V.barRep.Geometric ∧ V.barRep.Effective := by
  let W := V.qpRep.baseChange (QpBar ℓ)
  have iso : W.Iso V.barRep := V.baseChange_qpRep_iso
  have c : W.IsContinuous :=
    ((continuous_qpRep_iff V).mpr hc).baseChange (continuous_algebraMap _ _)
  have loc_eq (v) : W.loc v = (V.qpRep.loc v).baseChange (QpBar ℓ) := rfl
  constructor
  · refine iso.geometric_iff.mp ⟨c,(finitelyRamified_baseChange_iff _).mpr hr,
      fun v => ⟨c.loc v, fun e => ?_⟩⟩
    rw [loc_eq, dRAdmissible_baseChange_iff]
    exact (hdR v e).1
  · rw [Effective,← iso.ht]
    refine effective fun v e k hk => ?_
    suffices bot : (W.loc v).DdRFil (pGal v.Comp ℓ e) 1 = ⊥ by
      refine le_bot_iff.mp (le_trans ?_ bot.le)
      exact inf_le_inf_left _ (PT.fil_anti (by omega))
    rw [loc_eq]
    let X := V.qpRep.loc v
    change (X.baseChange (QpBar ℓ)).DdRFil _ _ = ⊥
    apply le_bot_iff.mp
    intro x hx
    obtain ⟨x,rfl⟩ := (X.baseChangePT (QpBar ℓ)).surjective x
    rw [baseChange_mem_DdRFil, (hdR v e).2, Submodule.baseChange_bot, Submodule.mem_bot] at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split
