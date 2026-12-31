module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.ShuttleSouvenir
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age

/-!
# Generation law for Bare Age (Papers 4,5)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG

open Shuttle PIT Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}

namespace Emission.Years

variable [Serre.Available.{0}] (x : Years K T) (U : UFrame I)

abbrev garden (F : Face) (m : T.Records) :=
  (x.stage U).hedge m F

abbrev raw (F : Face) (m : T.Records) :=
  Raw (x.garden U F m) (x.viewer m)

abbrev matrix (F : Face) (m : T.Records) :
    Enh (cpx (x.raw U F m)) (x.venue U .direct F m).C :=
  engrave _ _ (Graph.Rep.row ((x.scene U F m).gen .direct) (0 : Idle))

abbrev Gift (F : Face) (m : T.Records) (s : ℕ → ℕ) :=
  Souvenir (x.garden U F m) (x.viewer m) (x.venue U .direct F m)
    (G := relief F.plainHead.eff) ((x.scene U F m).gen .direct) (0 : Idle) s

end Emission.Years

namespace Shuttle

/-- Bare Generation interface. -/
class TicketLaw : Prop where
  gift : ∀ {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    [Serre.Available.{0}] {x : Emission.Years K T} {U : UFrame I} {p s d F m},
    x.Age U p s d F m → x.Gift U F m s

end Shuttle

lemma Emission.Years.Age.gift [Serre.Available.{0}] [TicketLaw]
    {x : Emission.Years K T} {U : UFrame I} {p s d F m} (h : x.Age U p s d F m) :
    x.Gift U F m s := TicketLaw.gift h

end OAI.NumberTheory.Langlands.LatticeModifications
