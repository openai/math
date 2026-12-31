module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Emit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.KilnAPI

/-! Peeling emitted sections for any peeler from the kiln. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open FundamentalCurve

class EmitAPI : Prop where
  peels {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K]
    {c : Backdrop T} {A : T.Atlas} [A.Valid] [A.Unit] {P : (c.seat A).Peeler}
    (hk : c.Kilned A P) (hp : P.Valid) : c.PeelsSections A P

theorem Backdrop.Kilned.peelsSections [EmitAPI] {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {c : Backdrop T} {A : T.Atlas} [A.Valid] [A.Unit] {P : (c.seat A).Peeler}
    (hk : c.Kilned A P) (hp : P.Valid) : c.PeelsSections A P :=
  EmitAPI.peels hk hp

end OAI.NumberTheory.Langlands.GaloisReciprocity
