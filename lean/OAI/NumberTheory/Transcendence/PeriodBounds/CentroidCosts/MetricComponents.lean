module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Unbounded
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ClosureLattice
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Metric component and closures (specification)

*Arithmetic estimates* B3, including unbounded presentations, unequal scales, blocks;
closed convex small completion in B4.
Use with OperatorBounds lattice identification and CentroidCosts generic metrics.
This imports the prior Room and Zone vocabulary — already includes
many properties (e.g. of the lattice and metric), but under
global assumptions; here with those assumptions packaged in.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts

open OAI.NumberTheory.Transcendence.Schanuel
open ShiftedLattice Presentation
open Filter Topology MeasureTheory
open scoped ENNReal

namespace HallSpace

variable {ι : Type} [ClosureTheory]

section Pair
variable (C : PriceSystem ι) (X : Reg ι)

/-- Component criterion at natural scale. -/
structure Pairs : Prop where
  relation : Equivalence (Same (X := Ground C X))
  criterion (x y : Ground C X) : Same x y ↔ Criterion x y
  bounded (x y : Ground C X) (r : ℝ) :
    Strip x y r ↔ shift y (-r) ≤ x ∧ x ≤ shift y r
  strip_triangle {x y z : Ground C X} {r s : ℝ} : Strip x y r → Strip y z s → Strip x z (r+s)
  near {x y : Ground C X} {r : ℝ} : Strip x y r → Same x y

  cost (x y : Ground C X) : extendedSquared x y < ∞ ↔ Same x y
  unique {x y : Ground C X} {μ ν} :
    HasRelative x y μ → HasRelative x y ν → μ = ν
  law {x y : Ground C X} (h : Same x y) :
    ∃ μ, HasRelative x y μ ∧ HasRelative y x (μ.map Neg.neg) ∧
      Integrable id μ ∧ Integrable (fun z => z^2) μ ∧
      liftH (∫ z, z ∂μ) = vol y - vol x ∧
      ENNReal.ofReal (∫ z, z^2 ∂μ) = extendedSquared x y

/-- A complete realization in the ambient lattice. -/
structure Reads (B : Type 1) [Lattice B] [Book B] [MetricSpace B] (o : B)
    (inc : B → Ground C X) : Prop where
  metric : Priced B
  complete : CompleteSpace B
  geometry : CAT.Space B

  injective : Function.Injective inc
  order (x y) : inc x ≤ inc y ↔ x ≤ y
  joins (x y) : inc (x ⊔ y) = inc x ⊔ inc y
  meets (x y) : inc (x ⊓ y) = inc x ⊓ inc y
  shifts (x s) : inc (shift x s) = shift (inc x) s
  volumes (x) : liftH (vol x) = vol (inc x)
  gaps (x y) : liftH (gap x y) = gap (inc x) (inc y)
  calls (x y s) : liftH (call x y s) = call (inc x) (inc y) s
  origin : inc o = zeroPt C X
  zero : vol o = 0

  relative_eq (x y) : HasRelative (inc x) (inc y) (relative x y)
  cost_eq (x y) : extendedSquared (inc x) (inc y) = ENNReal.ofReal (dist x y ^ 2)

end Pair

section Completion
variable (σ : Kind) (C : PriceSystem ι) (A : Safe C.mood)

/-- Bounded valid locus. -/
def Initial (x : Ground C A) : Prop :=
  x.Valid σ ∧ ∃ r, Strip x (zeroPt C A) r

/-- Metric completion of the bounded valid presentations. -/
structure Area : Prop where
  read : Reads C A (Zone σ C A) (zoneO σ C A) Zone.val
  image : Set.range (Zone.val (σ := σ) (X := A)) = {x | Settled σ x}
  valid (x : Ground C A) (h : x.Valid σ) :
    x ∈ Set.range (Zone.val (σ := σ) (X := A)) ↔ Same (zeroPt C A) x

  origin : Initial σ C A (zeroPt C A)
  joins {x y} : Initial σ C A x → Initial σ C A y →
    Initial σ C A (x ⊔ y) ∧ Initial σ C A (x ⊓ y)
  shifts {x} : Initial σ C A x → ∀ t, Initial σ C A (shift x t)

  dense : Dense {x : Zone σ C A | Initial σ C A x.val}
  clipping (x : Zone σ C A) (r : ℝ) (hr : 0 ≤ r) :
    x.val.Valid σ → Initial σ C A (clip x (zoneO σ C A) r).val

  room : Isometry (Zone.point (σ := σ) (X := A))
  inclusion : Isometry (Zone.toStrictComponent (σ := σ) (A := A))
  included (x : Zone σ C A) : x.toStrictComponent.val = x.val
  closed : IsClosed (Set.range (Zone.toStrictComponent (σ := σ) (A := A)))
  convex : CAT.Geoconvex (Set.range (Zone.toStrictComponent (σ := σ) (A := A)))

end Completion

/-- Unequal registers: extended totals even outside any one component. -/
structure Totals (C : PriceSystem ι) (d : Bulk ι) : Prop where
  measurable {X} (x y : AmbientLattice C d X) :
    Measurable fun s => amount (call x y s)
  finite {X} (x y : AmbientLattice C d X) (s r : ℝ) (h : call x y s = liftH r) :
    0 ≤ r ∧ amount (call x y s) = ENNReal.ofReal r
  integral {X} (x y : AmbientLattice C d X) (f : ℝ → ℝ) (h : ∀ s, call x y s = liftH (f s))
      (i : IntegrableOn f (Set.Ioi 0)) :
    extendedIntegral x y = ENNReal.ofReal (∫ s in Set.Ioi 0, f s)
  weight {X} (x y : AmbientLattice C d X) (f : ℝ → ℝ) (h : ∀ s, call x y s = liftH (f s))
      (e : Bulk ι) (p : C.Fits d e) :
    (∀ s, call (x.rescale p) (y.rescale p) s = liftH (f s * C.ratio d e)) ∧
    extendedIntegral (x.rescale p) (y.rescale p) =
      extendedIntegral x y * ENNReal.ofReal (C.ratio d e)
  push {X Y} (x y : AmbientLattice C d X) (M : Mats Y X) (h) :
    (∀ s, call (x.push Y M h) (y.push Y M h) s ≤ call x y s) ∧
    extendedIntegral (x.push Y M h) (y.push Y M h) ≤ extendedIntegral x y ∧
    (∀ s, (shift x s).push Y M h = shift (x.push Y M h) s)
  pull {X Y} (x y : AmbientLattice C d X) (M : Mats X Y) (h) :
    (∀ s, call (x.pull Y M h) (y.pull Y M h) s ≤ call x y s) ∧
    extendedIntegral (x.pull Y M h) (y.pull Y M h) ≤ extendedIntegral x y ∧
    (∀ s, (shift x s).pull Y M h = shift (x.pull Y M h) s)

/-- Two equal blocks in split coordinates. -/
structure Blocks (C : PriceSystem ι) (X Y : Reg ι) : Prop where
  joined (d : Bulk ι) (x x' : AmbientLattice C d X) (y y' : AmbientLattice C d Y) :
    x.sum y ⊔ x'.sum y' = (x ⊔ x').sum (y ⊔ y')
  law (eq : ∀ i, X.dim i = Y.dim i)
      (x : AmbientLattice C (X.sum Y).bulk X) (y : AmbientLattice C (X.sum Y).bulk Y) (t u : ℝ) :
    let a : Ground C (X.sum Y) := x.sum y
    let b : Ground C (X.sum Y) := (shift x t).sum (shift y u)
    Strip a b (max |t| |u|) ∧
    HasRelative a b (ProbabilityTheory.bernoulliMeasure t u ⟨1/2, by constructor <;> norm_num⟩) ∧
    (u = -t → vol b = vol a ∧ extendedSquared a b = ENNReal.ofReal (|t| ^ 2))

end HallSpace

open HallSpace

/-- The cloud metric on both completions, component criterion and totals. -/
def AreaClaim : Prop :=
  ClosureTheory ∧ ∀ [ClosureTheory] (ι : Type) (C : PriceSystem ι),
    (∀ X, Pairs C X ∧ Reads C X (Room C X) (roomO C X) Component.val) ∧
    (∀ σ A, Area σ C A) ∧ (∀ d, Totals C d) ∧
    (∀ X Y, Blocks C X Y)

end OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts
