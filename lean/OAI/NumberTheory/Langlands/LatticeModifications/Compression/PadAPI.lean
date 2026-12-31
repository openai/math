module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Limit
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.OK
public import OAI.NumberTheory.Langlands.EN.ReadingDefs

/-!
# API specification: adding a pad

Paper 4 `comp:pad`, independent contribution to the message.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

class PadAPI : Prop where
  pad {ι B : Type} [Fintype ι] [AddCommGroup B] [Finite B]
    {M : Lab finiteKit} {D : ALab finiteKit} {H : Geo finiteKit}
    {w : ℝ} {m : Msg ι B M} {J : Mark ι B D} {T : ℝ} {x : State H D.lab}
    (ok : OK w m J T x) (P : Lab finiteKit) (f : P → G ι B) :
    let m' := m.pad P f
    let c := T * cost m J T x
    let err := 100 * √(c + T * √(c * rate H P))
    let y := compress m' J T x
    OK w m' J T x ∧
    cost m' J T x ≤ cost m J T x ∧
    dist (heat (.snd ..) y T) (compress m J T x ⊗ₑ anchor H P T) ≤ err ∧
    |entropy (.snd ..) y| ≤ err * √(rate H P)

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
