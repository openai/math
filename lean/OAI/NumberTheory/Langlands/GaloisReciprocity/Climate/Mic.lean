module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rim.Law
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate
public import OAI.NumberTheory.Langlands.PortPiece

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open EN

/-- Unit marker of a static surjection. -/
def Climate.mic {S} (C : Climate S) : Rim.Mic S where
  mark {_ B} x := C.tag x.port (1 / Real.sqrt (Real.log (Nat.card B)))

theorem Climate.mic_mark {S} (C : Climate S) {A B : Alphabet} (x : Piece A B) :
    C.mic.mark x = C.tag x.port (1 / Real.sqrt (Real.log (Nat.card B))) := rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity
