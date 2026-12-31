module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Intrinsic
public import OAI.NumberTheory.Langlands.FundamentalCurve.RecoveryCoverAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Level
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo.PseudoDeck
public import OAI.NumberTheory.Langlands.Stabilizers

/-!
# Actual recovery candidates (with upstream packages and simplicity)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Sites Context Recovery

variable [HaveCurve] {B : Base} [B.Valid] [B.R.NeutralTensor]
  (T : Tower B) [T.Valid] [SecondCountableTopology T.K]

local notation "L" => (Level.full : T.Level)
abbrev recGround := (L).ground
abbrev recDeck : Deck (L).stack T.recGround.Z :=
  (L).game.diagram.deck (shiftHom _)
abbrev overDeck : Deck ((L).curve.oneStage true) T.recGround.Z :=
  (L).curve.deck true (shiftHom _)

theorem recCandidate (h : T.UnarySimple) : Candidate T.recDeck (L).onStack :=
  ⟨h, @Level.stackUnary _ _ _ _ _ (by infer_instance) _⟩

theorem overCandidate (h : T.OverSimple) : Candidate T.overDeck (L).line :=
  ⟨h, @Level.lineUnary _ _ _ _ _ (by infer_instance) _ _ _⟩


example : T.recGround.OrbitRules := inferInstance
example : IsSite (L).stack := inferInstance

variable [HavePrimeDistribution]

local instance : GalCompact T.recGround.K := inferInstanceAs (GalCompact T.K)
local instance : Stabilizers T.recGround.K := inferInstanceAs (Stabilizers T.K)

omit [HaveCurve] in
theorem recGalois : GaloisCharacterization T.recGround.K :=
  galois_characterization T.K

def recLabels : Labels T.recGround where
  points := Homeomorph.refl _
  act _ _ := rfl

example : StabProjection T.recGround.K := inferInstanceAs (StabProjection T.K)
example : PrimeDistribution T.recGround.K := inferInstanceAs (PrimeDistribution T.K)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
