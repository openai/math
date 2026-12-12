module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.TransverseSquares
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Fusion
public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.MetricComponents

/-!
# Tensor Q, then split

More explicit duplication pin for *Arithmetic estimates* H3e, over and above RayFusion.
Read Q as wire-zero origin. Allow arbitrary permutations on the two copies.
Average metrics etc. as there. And a small supplement on two-sector
relative laws and distances (at natural scale, as always):
even for pairs away from the origin component.

Related credits: RayFusion, RayPatio, Supply.Split. See solution for adaptations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.TensorSplitting

open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation
open Supply

variable {ι : Type}

section
variable {m : ValuedScale ι}

/-- First relabel the control to its two equal sectors, then distribute
(that's the split-coordinate identification). Finally permute in each sector. -/
def diptych {X S D Y : Safe m}
    (e : ∀ i, S i ≃ D i ⊕ D i) (l r : ∀ i, (X ◇ D) i ≃ Y i)
    (i : ι) : (X ◇ S) i ≃ (Y.sum Y) i :=
  ((Equiv.prodCongr (.refl _) (e i)).trans (.prodSumDistrib ..)).trans
    ((l i).sumCongr (r i))

end

section
variable [OperatorBounds] {C : PriceSystem ι}

def perm {A B : Safe C.mood} (e : ∀ i, A i ≃ B i) (x : StrictComponent C A) : StrictComponent C B :=
  AdmissibleGate.act C (AdmissibleGate.perm e) x

def Q (C : PriceSystem ι) (A : Safe C.mood) : StrictComponent C A :=
  (hallO C A).toStrictComponent

open ShiftedLattice CentroidCosts
open scoped NNReal

/-- Two equal sectors even outside origin component. -/
structure Beyond (C : PriceSystem ι) (X : Reg ι) : Prop where
  same (x y x' y' : Ground C X) :
    Same (stack x y) (stack x' y') ↔ Same x x' ∧ Same y y'
  mixed (x y x' y' : Ground C X) {μ ν} :
    HasRelative x x' μ → HasRelative y y' ν →
      HasRelative (stack x y) (stack x' y')
        ((1/2 : ℝ≥0) • μ + (1/2 : ℝ≥0) • ν)
  metric (x y x' y' : Ground C X) :
    extendedSquared (stack x y) (stack x' y') =
      extendedSquared x x' / 2 + extendedSquared y y' / 2
  point (k : Kind) (x y : Ground C X) :
    Settled k (stack x y) ↔ Settled k x ∧ Settled k y

structure Pins (C : PriceSystem ι) : Prop where
  beyond (X) : Beyond C X
  -- Extra pin also directly on raw sector coordinates
  block (d : Bulk ι) (X₁ X₂ Y₁ Y₂ : Frame ι)
      (e : ∀ i, X₁ i ≃ Y₁ i) (f : ∀ i, X₂ i ≃ Y₂ i)
      (x : AmbientLattice C d X₁) (y : AmbientLattice C d X₂) :
    (x.sum y).push (Y₁.sum Y₂) _ (fun i => .pmat ((e i).sumCongr (f i))) =
      (x.push Y₁ _ (fun i => .pmat (e i))).sum (y.push Y₂ _ (fun i => .pmat (f i)))
  -- StrictComponent: Q is a legitimate second argument
  fruit (A) : TransverseComparison.Fruit (Q C A)
  fixed (p : TransverseComparison.Rack C) (g : TransverseComparison.Garden p)
      (X S D Y : Safe C.mood)
      (e : ∀ i, S i ≃ D i ⊕ D i) (l r : ∀ i, (X ◇ D) i ≃ Y i)
      (x : StrictComponent C X) :
    let b := p.put x (Q C D)
    (perm (B := Y.sum Y) (diptych (D := D) (Y := Y) e l r) (p.put x (Q C S))).val =
      stack (perm (B := Y) l b).val (perm (B := Y) r b).val
  amplified [Stabilize.{1,1}] {M} (L : Nook C M) (c : MidpointTree L)
      {I J K : L.D → Type 1} [∀ d, Infinite (I d)] [∀ d, Infinite (K d)]
      {u : Rename I K} {v : Rename J K} (h : Separate u v)
      (X S D Y : Safe C.mood)
      (e : ∀ i, S i ≃ D i ⊕ D i) (l r : ∀ i, (X ◇ D) i ≃ Y i)
      (x : Whole C L I X) :
    let t := table C L
    let b := t.tensor h x (Whole.o C L J D)
    t.gate (AdmissibleGate.perm (diptych (D := D) (Y := Y) e l r)) (t.tensor h x (Whole.o C L J S)) =
      c.sum (t.gate (AdmissibleGate.perm (Y := Y) l) b) (t.gate (AdmissibleGate.perm (Y := Y) r) b)

end

/-- Additional pins to read jointly with, in particular,
the global `TransverseComparison.Claim` and `CentroidCosts.AreaClaim` parts (ChecklistRelease
solutions for these claims: see RayPatio and HallSpace). -/
def Claim : Prop :=
  TransverseComparison.Claim → CentroidCosts.AreaClaim → ∀ {ι : Type} [OperatorBounds] (C : PriceSystem ι), Pins C

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.TensorSplitting
