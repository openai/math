module

public import OAI.NumberTheory.Langlands.FundamentalCurve.EnoughLocal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Places

/-!
# The character spine
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

/-- Character and place results. Does **not** include Reg, though uses it in proof. -/
class HaveCharacter : Prop extends EnoughLocal where
  character {B : Base} [B.Valid] (T : Tower B) [T.Valid] : CharacterLaw T.K
  places {B : Base} [B.Valid] (T : Tower B) [T.Valid] : PlaceLaw T.K

attribute [instance] HaveCharacter.character HaveCharacter.places

end OAI.NumberTheory.Langlands.FundamentalCurve
