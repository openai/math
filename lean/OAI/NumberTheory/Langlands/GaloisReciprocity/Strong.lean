module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.TraceExtension

public import OAI.NumberTheory.Langlands.FreshTheorem.Fresh

/-!
# Away trace comparison

Pass from split places to ℚ by varying the splitting field.
Then descend the comparison to every field.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]

namespace Selection

variable [PeriodRings] [WeakBase K] [Weak K] [FreshTheorem]
  [TensorSS] [GeoAPI] [IndGeomAPI] [IndFrobAPI] [SatakeAPI K] [LiftAPI K] [AdjAPI K]
  [SplitTrace K] [SplitLoc] [LocMackey K] [Lines K]
  [GeoWeightPurity] [ArtGeo] [ArtSep] [PacketRule K] [LocCompatible K]

/-- Weil trace comparison away from the coefficient prime. -/
theorem awayTrace : AwayTrace K where
  spec e := by
    intro p _ ι X v hg hv
    refine away_of_at (fun w => ?_) hg
    obtain ⟨a, _⟩ := MotionArc.exists_arc K (.id ℚ) e e
    apply At.descend a
    let p' : Nat.Primes := ⟨p, Fact.out⟩
    let v' := v.restrict a.f.base
    obtain ⟨F, _, _, _, hs, _⟩ := FreshTheorem.exists_fresh {p', v'.p} Set.finite_empty
    intro _ _
    exact at_rat K ι (ClosureHom.of (algebraMap ℚ F)) w v' (hs p' (by simp)) (hs v'.p (by simp))
      (by rwa [show v'.p = v.p from FinPlace.p_restrict ..])

end Selection

lemma backward [PeriodRings] [FreshTheorem] [SatakeAPI K] [ArchAPI K] [LiftAPI K]
    [AdjAPI K] [BackwardZero K] [Lines K] [Weak K] :
    Backward K := by
  obtain ⟨F, _, _, hF, _⟩ := FreshTheorem.exists_fresh ∅ Set.finite_empty
  exact parity hF (ClosureHom.of (algebraMap ℚ F))

end OAI.NumberTheory.Langlands.GaloisReciprocity
