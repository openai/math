module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.GenMetering
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StableKit.StableKit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.StageSplit
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveHeat.HeatAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Clean
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Unary.UnaryLift
import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryBackground
import OAI.NumberTheory.Langlands.FundamentalCurve.Game.UnaryStage
import OAI.NumberTheory.Langlands.FundamentalCurve.Saturation
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixRoom
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.CleanBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.StagePencil
import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Equipping a level kit
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ED Forms Pairing Shadow Global

private lemma merges_imp {k W : Type} [Field k] {P : Pool W} {M : Type} {m : M → Model k P}
    {B : Stage m} {a b} (h : B.Merges a) (e : ∀ f, a f → b f) : B.Merges b where
  pack I J i j d := by
    obtain ⟨_,_,t,rest⟩ := h.pack I J i j d
    exact ⟨_,_,e _ t,rest⟩
  return_ A I J i j d := by
    obtain ⟨_,_,t,rest⟩ := h.return_ A I J i j d
    exact ⟨_,_,e _ t,rest⟩

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable (L : T.Level) [Points B.k] [L.CoreScores] [L.Table]
variable {H : Harmonic L.ground.K}

section physical
variable [HaveShadow] [HaveHeat] [B.Valid] [T.Valid] [L.Running]

omit [Points B.k] in
lemma equip_desk (P : L.opMeter.Priced)
    (splits : L.frame.StateSplittable' (m := fun _ => B.model) (W := L.wires)
       (L.kit H).unaryStage 1 L.score)
    (d : Deco (L.kit H).unaryChart) [((L.kit H).desk d).Valid] (hd : ¬ d.unitBills)
    (mk : ((L.kit H).desk d).Marked) :
    ((L.kit H).desk d).Equipped := by
  have := CoreScores.play (L := L)
  have bg := L.operators.single_stage.background L.frame_good d
  have pack := L.merges (L.kit H).unaryStage (L.amplifies _)
  have hc : L.frame.HasClear (L.kit H).unaryStage := L.hasClear Nat.one_pos
  let X := (L.kit H).desk d
  have : (Desk.onWires (m := fun _ => B.model) (W := L.wires)
      (L.kit H).unaryStage 1 L.score d).Valid := inferInstanceAs X.Valid
  exact {
    background := bg
    audit := X.audit L.hasDebit (fun h => (hd h).elim)
    marked := mk
    pencils := HaveSupply.pencils B
    diffuse := fun _ => L.frame_good.hasDiffuse L.diffuse _ hc _
    sylvester := inferInstanceAs L.score.Sylvester
    longView := inferInstanceAs L.score.LongView
    merges := merges_imp pack fun _ hf => (hf.clean 1).pres L.frame_good
    close := (Stage.closedTheorem _ (hc.matrixRoom L.frame_good.toSound pack)).canClose
    planted := by
      change (Desk.onWires (m := fun _ => B.model) (W := L.wires)
        (L.kit H).unaryStage 1 L.score d).Planted
      exact Desk.planted_onWires _ _ _ d L.frame_good L.kerSplit splits
        (HaveHeat.heats L.frame_good L.engine_valid P) bg.rat }

end physical

variable [Division] [Algebra K0 B.k] [Points.FramesAPI B.k]
  [L.HasToSt] [L.StableHeight] [L.Stable]

lemma dense_stableUnary (H : Harmonic L.ground.K) : DenseRange (L.kit H).stableUnary := by
  have := CoreScores.play (L := L)
  have := Stable.hasSt (L := L)
  intro x
  obtain ⟨y,rfl⟩ := StableHeight.surj x
  refine closure_minimal ?_ (isClosed_closure.preimage L.toSt.continuous) (L.dense_echo y)
  rintro z ⟨X,C,ρ,p,h⟩
  refine subset_closure ?_
  rw [L.sees_toSt h.sees]
  exact L.operators.single_stage.vWire_chart L.frame_good h.sees.pos ρ Stable.wireStable h.strict p

variable [HaveShadow] [HaveHeat] [B.Valid] [T.Valid] [L.Running]
  [L.TransversePrices] [Points.HeightAPI B.k]
  [HaveOmega B.k] [RatPSD.StepAction] [Pinching B.k] [Recovery]

lemma genStableKit (P : L.opMeter.Priced)
    (splits : L.frame.StateSplittable' (m := fun _ => B.model) (W := L.wires)
       (L.kit H).unaryStage 1 L.score)
    (g : L.height ≃ₗᵢ[ℂ] H) (hg : ∀ z x, g (L.hPull z x) = H.pull z (g x)) :
    L.StableKit (L.genMetering g) := by
  have v := L.genMetering_valid g P hg
  have s : (L.genMetering g).ModelsStable (L.stableEquiv.trans g) := fun _ _ _ => rfl
  exact {
    valid := v
    stable := ⟨_,s⟩
    settled := v.settled s {
      prepared := fun d hd mk =>
        have := v.desk mk
        L.equip_desk P splits d hd mk
      hasSt := Stable.hasSt
      dense := L.dense_stableUnary H }
    perp := fun _ _ hf _ hx => L.transverseFee_clean hf hx }
