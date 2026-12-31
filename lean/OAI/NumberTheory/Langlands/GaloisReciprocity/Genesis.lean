module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Valid
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sound
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sampling
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Excess
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Pad
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Clings
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Exposure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Mantle

/-!
# Construction of pressure surfaces

API specification for P8 §72.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections FundamentalCurve TopologicalSpace

class GenesisAPI : Prop where
  genesis {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K]
    (c : Backdrop T) [c.Valid] (A : T.Atlas) [A.Valid] [A.Unit]
    {S : Static} (b : MountOp S B.R) (hb : b.Valid) :
    ∃ F : Surface c.sky S, ∃ D : Deck (c.seat A) b F, ∃ P : (c.seat A).Peeler,
      F.Sound ∧ F.Sampling ∧ F.Excess ∧ F.Pad ∧
      D.Good ∧ P.Valid ∧ D.Clings P ∧ (D .low).Exposed ∧ (D .high).Fair ∧
      (D .low).Mantle

namespace Backdrop

export GenesisAPI (genesis)

end Backdrop

end OAI.NumberTheory.Langlands.GaloisReciprocity
