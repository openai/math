module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.CameraAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.CloseupAPI
public import OAI.NumberTheory.Langlands.Matinee
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Focus
import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Flip
import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Spray

/-!
# Collecting the camera theorems
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections Seat Arith

variable [RawAPI] [CloseupAPI]

private theorem ready {R : Arith} [Ambient R] [Full R] [Trimmed R] {K : Sky} {S : Static}
    {k : Seat R K} {b : MountOp S R} {P : k.Peeler}
    {F : Surface K S} {s : Side} {D : SideDeck k b F s}
    (hk : k.Valid) (hb : b.Valid) (hp : P.Valid) (hs : F.SlotLaw)
    (hd : D.Good) (hc : D.Clings P) : D.Ready where
  law := RawAPI.laws hk
  mount := hb
  slot := hs
  deck := hd
  pane := (CloseupAPI.closeup hk hp).toPaneLaw
  marg x := (CloseupAPI.closeup hk hp).marginal (hd.normal x).read (fun H => hc H x)

public theorem camera_proof [EvalRank] [MatineeAPI] : CameraAPI where
  install hk hb hp hs hd hc := by
    obtain ⟨l, h⟩ := (ready hk hb hp hs hd hc).installed
    exact ⟨l, h.lensLaw, h.focusLaw, h.exposed⟩
  flip hk hb hp hs hd hc hh ha :=
    SideDeck.flipFair (fun s => ready hk hb hp hs (hd s) (hc s)) ha hh
  gathers hk hb hp hs hd hc hf := (ready hk hb hp hs hd hc).gathers hf

end OAI.NumberTheory.Langlands.GaloisReciprocity
