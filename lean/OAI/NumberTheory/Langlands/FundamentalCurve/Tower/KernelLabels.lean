module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StagesProof
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.CoverTowerProof
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.TransverseWire

/-!
# Regular labels for level kernels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open CategoryTheory.Langlands

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

open Transverse

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K]
variable [WitnessAPI] [BaseStrongAPI] [BaseTailsAPI] [LieQuotientSeparationAPI]
variable [LevelCoverAPI] [TowerCompletionAPI]

theorem kernelLabels : T.KernelLabels := by
  intro L
  have : CompactSpace L.kernel := isCompact_iff_compactSpace.mp L.isClosed_kernel.isCompact
  have : SecondCountableTopology L.kernel :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have mass : T.unary.mass = len B.R.N :=
    funext fun X => mass_ofCategory B.R.G (B.R.nGen X)
  have := (BaseStrongAPI.strong B).universal.hasTransverse T.unary mass
  have := T.complete.complete
  have hc : L.kAct.IsContinuous := fun _ p =>
    (T.complete.continuous p).comp (continuous_const.prodMk continuous_subtype_val)
  have ht : Tails T.unary.mass := mass.symm ▸ BaseTailsAPI.tails B
  have inj : Function.Injective L.kAct.act := fun _ _ e => Subtype.ext (T.faithful e)
  obtain ⟨Y,hy,m,_,he⟩ := WitnessAPI.regular ht _ hc inj
  exact ⟨Y,m,hy.symm ▸ one_pos,he⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
