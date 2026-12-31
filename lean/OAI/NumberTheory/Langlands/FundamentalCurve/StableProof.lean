module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelStableAPI.StableAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.CategoryTheory.Langlands.WitnessAPI.WitnessAPI
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
public import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseTails
import OAI.NumberTheory.Langlands.WireSys.Stable
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.TransverseWire

/-!
# Stable intermediate subsystem descent
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory.Langlands

open scoped Ac

open ArithmeticIntersections

open WireSys Transverse

theorem levelStableAPI [WitnessAPI] [BaseStrongAPI] [BaseTailsAPI] [TowerCompletionAPI] :
    LevelStableAPI where
  descend {B} _ _ T _ _ H K U hh hu hs le hk := by
    have mass : B.R.wires.mass = len B.R.N :=
      funext fun X => mass_ofCategory B.R.G (B.R.nGen X)
    have := (BaseStrongAPI.strong B).universal.hasTransverse B.R.wires mass
    have ht : Tails B.R.wires.mass := mass.symm ▸ BaseTailsAPI.tails B
    have := T.complete.attained
    have : CompactSpace H := isCompact_iff_compactSpace.mp hh.isCompact
    have : SecondCountableTopology H :=
      Topology.IsInducing.subtypeVal.secondCountableTopology
    let a := T.D.action.comp ((MonoidHom.inr _ _).comp H.subtype)
    have hc : a.IsContinuous := fun _ p =>
      (T.complete.continuous p).comp (continuous_const.prodMk continuous_subtype_val)
    have hs' : a.Stable U := fun g _ _ => hs g.val g.property
    have he : a.fix Set.univ ≤ U :=
      fun _ _ hp => le (fun g hg => hp ⟨g,hg⟩ trivial)
    rw [RightAct.stable_eq (S := T.D.sub.sys) ht hc hu hs' he]
    intro X x hx g hg
    apply hx g.val
    apply hk g.val g.property
    intro Y y hy
    exact congrArg U.incl.app (hg ⟨y,hy⟩)

end OAI.NumberTheory.Langlands.FundamentalCurve
