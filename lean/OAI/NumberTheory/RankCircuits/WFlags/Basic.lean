/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Flags.Zip
public import OAI.NumberTheory.RankCircuits.Flags.Lift
public import OAI.NumberTheory.RankCircuits.Square.WC.Clip

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

namespace Square.Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y : C.Obj} {X' Y' : HPrime → H.Obj} {p : HPrime}
  (a : W.Bundle X X') (b : W.Bundle Y Y')

/-- Flag degree. -/
@[layer_integral] def dg (F : X.Flag) (k : t.Speed := t.fast) : G.R :=
  F.lift fun U => a.d U k

@[legal] theorem legal_dg [C.Compact] : Legal (@dg G _ C _ H t W) := by unfold dg; legal

variable [W.Sound]

def dye (hp : p ∈ t.primes) : CutMap X (X' p) :=
  ⟨a.red p, a.red_mono hp, a.red_bot hp, a.red_top hp, by have : Legal X' := a.legal_hot; legal⟩

open Classical in
/-- Reduction flag (zero outside the primes). -/
def dy (p : HPrime) (F : X.Flag) : (X' p).Flag :=
  if hp : p ∈ t.primes then (a.dye hp).map F else 0

omit [W.Sound] in
@[legal] theorem legal_dye : Legal (@dye G _ C _ H t W) := by unfold dye; legal

omit [W.Sound] in
@[legal] theorem legal_dy : Legal (@dy G _ C _ H t W) := by unfold dy; legal

lemma cut_dy (hp : p ∈ t.primes) (F : X.Flag) (x) :
    (a.dy p F).cut x = a.red p (F.cut x) := by rw [dy,dite_eq_left hp]; rfl

lemma dy_eq (hp : p ∈ t.primes) (F : X.Flag) :
    a.dy p F = (a.dye hp).map F := dite_eq_left hp

end Square.Curve.Bundle
end OAI.NumberTheory.RankCircuits
