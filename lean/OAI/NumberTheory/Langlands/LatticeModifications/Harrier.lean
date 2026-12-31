module

public import OAI.NumberTheory.Langlands.LatticeModifications.Spools
public import OAI.NumberTheory.Langlands.Low.Road
public import OAI.NumberTheory.Langlands.LocalWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalComparison

/-!
# Root and slot provenance for the airport
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open ArithmeticIntersections Arith _root_.MeasureTheory

/-- For precision about “final repetition”: our frame can literally
be taken to be a composite of two countably incomplete repetitions.
This records the frame used, not a category equivalence. -/
inductive DoubleFlight : {I : Type} → UFrame I → Prop where
  | prod {I J : Type} (U : UFrame I) (V : UFrame J) [U.CI] [V.CI] :
      DoubleFlight (U.prod V)

variable (R : Arith) [SlopeTensor R] (v : R.Place) [v.Central]

/-- A choice induced by reflection via arithmetic reversal. -/
inductive WindowRoots : (st : StarTensor v.Tors) → @WindowTensor _ _ _ _ _ _ _ st → Prop where
  | reflect [EvalSimplex] {A : Arith} [SlopeTensor A] (r : Reversal R A)
      [(r.place v).Central] (p : (r.reflects v).Agrees) :
      WindowRoots ((r.reflects v).mirror p).star ((r.reflects v).mirror p).windowTensor

variable [Full R] [Wires.ExtensionKit.{0,0}]
variable {N : Ac.{0}} [Tensor N] {S : Store.{0}} {D : ChartBook S}

local notation "spool" => SpoolData.length R.N

inductive Harrier (P : PackOn D N) (J : TFun N R.N) :
    {C : Ac.{0}} → [Abel C] → [TauDepth C] → [Measured C] → [LocalCore C] →
    [SemTensor C] → [TailTensor C] → [Subsingleton (Eval C)] →
    [StarTensor C] → [WindowTensor C] →
    SkySample v C → Low.Landing C P J → Prop where
  | road [Serre.Available.{0}] [LocalLimitsKit.{0,0}] [WindowLimitsKit.{0,0}]
      [st : StarTensor v.Tors] [wt : WindowTensor v.Tors] (root : WindowRoots R v st wt)
      {I : Type} (U : UFrame I) [U.CI] (double : DoubleFlight U) (e : v.Eval) :
      letI := U.evalLimit_subsingleton e.asLocal
      ∀ d : Low.Deployment U spool
          (U.lowSpool e.asLocal spool v.formalN (v.evlen_formalN e.asLocal)) P J,
        Harrier P J (pointSample R v U e) d.L

end OAI.NumberTheory.Langlands.LatticeModifications
