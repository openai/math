module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.World
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Picture
public import OAI.NumberTheory.Langlands.Stabilizers
import OAI.NumberTheory.Langlands.OrbitsPlaceLabel

/-!
# Compatibility with arithmetic stabilizers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Shadow Standard
open scoped Ac

variable {B : Base} [B.R.NeutralTensor]

variable (T : Tower B) [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

namespace CanvasCast

/-- Transport arithmetic-motion instances along the Canvas abbreviation. -/
scoped instance : GalCompact T.canvas.K := inferInstanceAs (GalCompact T.K)
scoped instance [Stabilizers T.K] : Stabilizers T.canvas.K :=
  inferInstanceAs (Stabilizers T.K)
scoped instance [Stabilizers T.K] [PrimeDistribution T.K] : PrimeDistribution T.canvas.K :=
  inferInstanceAs (PrimeDistribution T.K)
scoped instance [ComponentArtin T.K] : ComponentArtin T.canvas.K :=
  inferInstanceAs (ComponentArtin T.K)

end CanvasCast

open scoped CanvasCast

variable [HaveStabilizers] [B.Valid] [T.Valid]

theorem world : T.canvas.World := by
  intro S k
  change T.K at k
  change _ ↔ ∃ p ∈ S, ∃ a : PlacePt T.K, a.rational = FinPlace.ratEquiv.symm p ∧ (1,k) ∈ a.D
  constructor
  · rintro ⟨p,hp,_,⟨x,hx,rfl⟩,h⟩
    change T.high.CompactPt at x
    refine ⟨p,hp,x.asPlacePt,?_,?_⟩
    · rw [x.asPlacePt.rational_eq_label]
      erw [hx]
      rfl
    · change ((1,k) : T.high.Z) • x = x
      exact Level.CompactPt.pt_injective h
  · rintro ⟨p,hp,a,ha,h⟩
    refine ⟨p,hp,_,⟨a.asCompactPt,?_,rfl⟩,?_⟩
    · rw [a.rational_eq_label] at ha
      exact Place.ratEquiv.symm.injective ha
    · change ((1,k) : T.high.Z) • a.asCompactPt = a.asCompactPt at h
      exact congrArg Level.CompactPt.pt h

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
