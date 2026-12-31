module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Exhibit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Fledge
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.FillLoom
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.FillLoft

/-!
# Conditional Genesis assembly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit]

theorem assemble
    (trace : ∀ R : Arith, R.TraceKit)
    [Arith.HaveCanSpec] [HaveDiagActual]
    [Seat.CloseupAPI] [Seat.PeelAPI] [KilnAPI] [EmitAPI]
    [HaveScene] [HaveLevelWave] [WaveTheory.{0}]
    [ActiveTapeAPI] [KernelAPI] [PenaltyAPI] [CriterionAPI]
    [SocketAPI] [DiagonalAPI] [CameraAPI] [FurnaceAPI] [Surface.SamplingAPI]
    (trim : ∀ {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
      {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
      (L : Loom c A b), L.Trim) :
    GenesisAPI where
  genesis {B} _ _ {T} _ _ c _ A _ _ _ b hb := by
    have : House T := ⟨inferInstance, inferInstance⟩
    have : Loft A := fillLoft trace (fun r _ _ _ _ _ => fledge r)
    have : Braced b := ⟨hb⟩
    obtain ⟨L⟩ := exists_loom (A := A) (c := c) (b := b)
    exact L.finish (trim L)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
