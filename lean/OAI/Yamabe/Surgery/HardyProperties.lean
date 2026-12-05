module

public import OAI.Yamabe.Surgery.HardyCut
public import OAI.Yamabe.Monopole.AlmostKahlerValidDef
public import OAI.Yamabe.Localization.SignDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace OAI

/-!
# Sign propagation endpoint
-/

@[expose] public section

namespace Yamabe.Surgery

open TopologicalSpace Set Manifolds Monopole

/-- The sign propagation and volume conclusions, at fixed constants,
for all post-arc-surgery manifolds. -/
def HardyTransfer (C C' r R K : ℝ) : Prop :=
  ∀ {X E : Type} [TopologicalSpace X] [Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Model X E]
    [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X]
    (o : Orientation X) (g : Riemannian X) (a : X → TwistedAlmostKahler E) (ι : blockManifold ≃ X) (wall : Set X) (d : ℝ),
    (∀ x, TwistedAlmostKahler.Valid o g a x) →
    HardyCutoff ι wall d g (fun x ↦ (a x).axis) C →
    ExceptionalHardyBound ι g R C' r →
    Localization.SignInequality g univ (fun x ↦ (a x).axis) K (Real.exp (-1.005 * R)) ∧
      g.volumeMeasure.real univ = 8 * Real.pi ^ 2

end Yamabe.Surgery

end

end OAI
