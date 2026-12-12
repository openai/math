module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.ConeRobustness
public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.Split
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.PresentationOperations


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Fusion
open OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice CAT Presentation Circuit
open Supply

variable {ι : Type}

/-- Raw duplication formula: tensor any presentation (in scroll format)
with a wire, split into sectors. At scale multiplied by wire dimension. -/
def Emulsion [OperatorBounds] (C : PriceSystem ι) : Prop :=
  ∀ d (X : Frame ι) (p : Scroll C.mood d X) (S D : Reg ι)
    (e : ∀ i, S i ≃ D i ⊕ D i),
    ∃ h : C.Fits (d * D.bulk) (d * S.bulk),
    let j (i) := (Equiv.prodCongr (.refl (X i)) (e i)).trans (.prodSumDistrib ..)
    let x := ((p.prod (Scroll.origin _ D)).lat C).rescale h
    ((p.prod (Scroll.origin _ S)).lat C).push
      ((X.prod D).sum (X.prod D)) _ (fun i => .pmat (j i)) = x.sum x

structure TwinLaw {X Y : Type*} [Lattice X] [Book X] [MetricSpace X]
    [Lattice Y] [Book Y] [MetricSpace Y]
    [Space X] [Space Y]
    (g : X → X → Y) : Prop where
  curve a b a' b' s :
    call (g a b) (g a' b') s = (call a a' s + call b b' s) / 2
  metric a b a' b' :
    dist (g a b) (g a' b') ^ 2 = (dist a a' ^ 2 + dist b b' ^ 2) / 2
  vector o p a b a' b' :
    tangent (g o p) (g a b) (g a' b') ^ 2 =
      (tangent o a a' ^ 2 + tangent p b b' ^ 2) / 2

structure Rules [OperatorBounds] (C : PriceSystem ι) : Prop where
  raw : Emulsion C
  fixed (k : Kind) (X : Safe C.mood) :
    ∃ g : Zone k C X → Zone k C X → Zone k C (X.sum X),
      (∀ a b, (g a b).val = stack a.val b.val) ∧ TwinLaw g
  supply [Stabilize.{1,1}] {S} (L : Nook C S) (c : MidpointTree L)
    (I : L.D → Type 1) [∀ d, Infinite (I d)] (X : Safe C.mood) :
    TwinLaw (fun a b : Whole C L I X => c.sum a b)

def Claim : Prop := ∀ (ι : Type) [OperatorBounds] (C : PriceSystem ι), Rules C

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Fusion
