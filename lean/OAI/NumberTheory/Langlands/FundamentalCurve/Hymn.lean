module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Rightful
public import OAI.NumberTheory.Langlands.FundamentalCurve.DeletionLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Zones
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Curve

/-! Stamp Hymn. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Standard Shape Sites Forms

namespace Standard.Canvas

variable {k : Type} [Field k] (C : Canvas k)

/-- Restrict to a single upstairs node (before taking quotient by compact tags). -/
abbrev asLeaf (U : Deco.Family C.span.total) (i : Shape) :
    Deco.Family (C.sheet.obj ⟨⟨i⟩⟩) :=
  (U.restrict (C.span.incl _)).restrict (C.deck _).deck.incl

/-- Middle markings on the sheet, by restriction of the retained loci from
the right (see also the support comparison). -/
def midMarks (S : Cof) (e : ℕ ≃ S.val) : Markings (C.sheet.obj ⟨⟨mid S⟩⟩) :=
  fun i => (rightMarks C.span S e i).restrict
    (C.sheet.map (show C.Arrow (mid S) (right S) from
      arrow C.K (Set.Subset.refl _) 1 1))

end Standard.Canvas

namespace Tower

variable {B : Base} [B.R.NeutralTensor]

def Level.innerRegion {T : Tower B} [SecondCountableTopology T.K]
    (L : T.Level) [L.CompactLaws] (S : Cof) : L.ground.Region where
  set := {x : L.CompactPt | ∃ p ∈ S.val, x.label = some p}
  nonempty := by
    let p := S.enumerate 0
    obtain ⟨x,h⟩ := Level.CompactPt.label_surjective (L := L) (some p)
    exact ⟨x,p,p.property,h⟩
  stable := by
    change ∀ {x : L.CompactPt} (z : L.Z), (∃ p ∈ S.val, x.label = some p) →
      ∃ p ∈ S.val, (z • x).label = some p
    simp

variable (T : Tower B) [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

/-- Zones actually used to equip desks. -/
abbrev zones : T.canvas.Zones where
  center := T.high.innerRegion
  standard := T.low.finitePlaces

/-- Specifications of the decoration family on the standard span diagram.
(For the markings on the middle node, we have used the locus comparison and
taken pullback of the loci defining the right markings.) -/
structure Hymn (U : Deco.Family T.canvas.span.total) : Prop where
  exact (i) : (U.restrict (T.canvas.span.incl i)).Exact
  rightful : Rightful T.canvas.span U
  left (o) : T.canvas.asLeaf U .left = (T.high.game.xSetup T.high.score o).family
  middle (S e) : T.canvas.asLeaf U (.mid S) = (T.canvas.midMarks S e).native False
  placed : T.zones.Placed U

class HasHymn : Prop where
  obtain_hymn : ∃ U, T.Hymn U

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve
