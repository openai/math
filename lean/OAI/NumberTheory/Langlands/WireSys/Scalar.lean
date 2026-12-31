module

public import OAI.NumberTheory.Langlands.WireSys.Cover
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.OptimizerLaws.CoreSync
public import OAI.NumberTheory.Langlands.WireSys.Effective
import OAI.NumberTheory.Langlands.CocyclePrebalance
import OAI.NumberTheory.Langlands.WireSys.CocycleEmb
import OAI.MeasureTheory.Langlands.LocallyCompactPolish

/-!
# Arithmetic continuation, assembly
-/

public section
namespace OAI.NumberTheory.Langlands.WireSys

open MeasureTheory.Langlands

open scoped Ac

variable {B : Base} [B.R.NeutralTensor] [B.R.Coherent] [B.R.IsDense]
    [B.R.wires.Attained] [B.R.wires.Independent] [B.D.sub.sys.Attained]

attribute [local instance 90] polishSpace_of_lc

theorem scalar_continuation
    (pr : B.R.Pricing) (cool : pr.quoted.CanCool)
    (hs : B.P.scalarMotion.sample.OptimizerLaws)
    (eff : EffectiveTheorem.{0}) (cont : Continuation.{0})
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G]
    (haar : ∀ r : ℝ, 0 < r → ∃ Y, B.D.sub.sys.mass Y = r ∧
      ∃ v : B.D.sub.sys.Label Y G, v.law = haarProb G)
    (X : B.R.N) (p : B.R.wires.Label (X ⊗ₒ X) G)
    (hp : B.R.wires.IsCocycle X p) (hd : B.D.sub.HasLabel p) :
    ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H)
      (_ : MeasurableSpace H) (_ : BorelSpace H) (_ : IsCompactLie H)
      (D : B.R.wires.SubRightAct (TimeGroup H)) (m : B.R.wires.Label X G),
      _root_.OAI.NumberTheory.Langlands.FundamentalCurve.IsCover B D ∧ B.R.wires.Splits X p m ∧ D.sub.HasLabel m := by
  let i := B.D.sub.incl
  have hstage : pr.quoted.Stage (scalarFlow B) i := by
    refine ⟨cool, ?_, fun x t => hs.sync pr (Multiplicative.ofAdd t,1) x⟩
    have hc : B.D.action.IsContinuous := hs.toAction.D_continuous
    intro X x
    exact (hc x).comp (continuous_id.prodMk continuous_const)
  obtain ⟨p,rfl⟩ := hd.exists_lift
  have cp := i.label_isCocycle.mp hp
  obtain ⟨Y,hy,v,hv⟩ := haar (B.D.sub.sys.mass X)⁻¹ (inv_pos.mpr cp.pos)
  obtain ⟨H,_,_,_,_,_,q,cq,he⟩ := cp.effective eff hv
  obtain ⟨S,_,_,f,j,res,hj,hq,hsy⟩ := cont hstage cq
  have hm : B.R.wires.mass (X ⊗ₒ Y) = 1 := by
    rw [← i.mass_eq, mass_tensor, hy, mul_inv_cancel₀ cp.pos.ne']
  obtain ⟨D,hD,hcov⟩ := res.exists_cover pr hm j hj hsy
  obtain ⟨w,hw⟩ := (he f).mpr ⟨_,hq⟩
  refine ⟨H,_,_,_,inferInstance,inferInstance,D,j.label w,hcov,?_,?_⟩
  · have h := hw.emb j
    rw [← Emb.comp_label, hj] at h
    exact h
  · rw [hD]
    exact fun _ => j.app_mem_range _

end OAI.NumberTheory.Langlands.WireSys
