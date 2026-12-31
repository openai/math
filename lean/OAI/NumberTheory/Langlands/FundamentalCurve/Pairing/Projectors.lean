module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Model.Coin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Mask

/-!
# Physical projector events
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open Shadow

variable {G : Ground} {k W : Type} [Field k] {P : Pool W}
  {A : Arena G} (d : Model k P) (s : Scores A d.R)
open Forms

/-- Physical readings of all events on one row. -/
structure Projectors (i : P.I) (p : Event → d.R) : Prop where
  mem (S) : p S ∈ d.onWord {i}
  clear (S) : s.Clear (p S)
  rank (S) : s.rank (p S) ≤ mass S
  inf (S T) : p (S ⊓ T) = p S * p T
  compl (S) : p Sᶜ = 1 - p S

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
