module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BG.BGSong
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Lyrics
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Melody
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Credit

/-! # Vertical charges have degree credit -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
  {Y : Deck O σ} {D : Setting R} {r : Reading D O}
  {F : FieldOver R.toGround} {C : Scene S F} {ct : Y.Activation r C} {P : Y.Spar}

class LyricCredit (R : Roster) : Prop where
  credit {S : Shape R} {O : Layer S} {σ : Type} [Finite σ]
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F} {ct : Y.Activation r C} {P : Y.Spar}
    {cr : Y.Crest ct}
    (hy : Y.Valid) (hc : cr.Correct P) {a v}
    (h : P.Contributes ct a v) :
      Sampling.Credit cr (fun b => b.degree a) v

theorem Spar.Contributes.credit [Finite σ] [LyricCredit R] {cr : Y.Crest ct}
    {a v} (h : P.Contributes ct a v) (hy : Y.Valid) (hc : cr.Correct P) :
    Sampling.Credit cr (fun b => b.degree a) v :=
  LyricCredit.credit hy hc h

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
