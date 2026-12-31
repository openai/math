module

public import OAI.NumberTheory.Langlands.WireSys.Compact
public import OAI.NumberTheory.Langlands.WireSys.OfCategory
public import OAI.NumberTheory.Langlands.AF.Scales.ScalesScore
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Vector sections (neutral:sections) and their descent

Here is our encoding of the second descent condition of P4. Orthogonal
targets (group and ball with action) are quantified up to isomorphism.
We use the closed unit ball of vectors; as the sections are required
bounded, the unit bound can always be met by changing scale.

Cocycles use the triangle convention (see docs of `OAI.NumberTheory.Langlands.CocycleBasic`).
Likewise for a vector section on R × W (R the battery), use the equivalent
shared-battery formulation with independence explicit:

* independence: identical readings using two copies of R;
* on R × W × W, v₁ = p₁₂ v₂, including jointness.

Indeed in the separate-battery formulation one recovers the two readings
in independence from a common one on fresh factors, then can share by
independence. Conversely shared + independence gives the separate rule
by adding in the second battery and replacing a reading by an equal one.
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands

open scoped NumberTheory.Langlands.Ac

namespace Amal

open NumberTheory.Langlands

abbrev BallSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The action of G on V is isomorphic to the orthogonal ball action.
With a continuous action, G compact, this also pins down the topology:
the map into a product of copies of the ball recording action on every
point is a topological embedding. -/
def IsBallAction (G V : Type) [Group G] [MetricSpace V] [MulAction G V] : Prop :=
  ∃ n, ∃ u : G ≃* (BallSpace n ≃ₗᵢ[ℝ] BallSpace n),
    ∃ e : V ≃ᵢ (Metric.closedBall (0 : BallSpace n) 1),
      ∀ g x, (e (g • x)).val = u g (e x).val

section Wire

variable {C : Ac} [Tensor C] {S : WireSys C} {R R' W : C}
variable {G V : Type} [MeasurableSpace G] [MeasurableSpace V]

/-- Agreement on two batteries. -/
def Agree (v : S.Label (R ⊗ₒ W) V) (w : S.Label (R' ⊗ₒ W) V) : Prop :=
  v.cyl13 R' = w.lcyl R

variable [Group G] [MulAction G V] [MeasurableSMul₂ G V]

/-- Vector section. -/
structure VecSection (p : S.Label (W ⊗ₒ W) G) (v : S.Label (R ⊗ₒ W) V) : Prop where
  battery : S.mass R = 1
  indep : Agree v v
  joint : (p.lcyl R).Joint (v.cyl13 W)
  shared : ((p.lcyl R).prod (v.cyl13 W)).map (fun z => z.1 • z.2) measurable_smul = v.cyl12 W

end Wire

open WireSys (ofCategory)

variable {A B : Ac.{0}}
  [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  [Tensor B] [Abel B] [Measured B] [TensorMeasured B]

/-- Apply the tensor functor to a label on a pair. -/
def mapPair (j : TFun A B) (hj : j.toAF.Scales 1)
    {X Y : A} {G : Type*} [MeasurableSpace G]
    (p : (ofCategory A).Label (X ⊗ₒ Y) G) :
    (ofCategory B).Label (j X ⊗ₒ j Y) G :=
  let q : (ofCategory B).Label (j (X ⊗ₒ Y)) G := p.push (hj.rankHom _)
  q.iso (j.mul X Y).symm

/-- Descent of vector sections, neutral:conditions (2). -/
def SectionDescent (j : TFun A B) : Prop :=
  ∀ (hj : j.toAF.Scales 1)
    (G V : Type) [Group G] [TopologicalSpace G] [IsCompactLie G]
      [MetricSpace V] [CompactSpace V]
      [MeasurableSpace G] [BorelSpace G] [MeasurableSpace V] [BorelSpace V]
      [MulAction G V] [ContinuousSMul G V],
    IsBallAction G V →
    ∀ {W : A} {R : B} (p : (ofCategory A).Label (W ⊗ₒ W) G)
      (v : (ofCategory B).Label (R ⊗ₒ j W) V),
      (ofCategory A).IsCocycle W p →
      VecSection (mapPair j hj p) v →
      ∃ R' : A, ∃ w : (ofCategory A).Label (R' ⊗ₒ W) V,
        VecSection p w ∧ Agree v (mapPair j hj w)

/-- In case of base splitting, descent holds for every extension. -/
class SplitDescentAPI : Prop where
  of_split {A B : Ac.{0}}
    [Tensor A] [Abel A] [Measured A] [TensorMeasured A] [LengthComplete A]
    [Tensor B] [Abel B] [Measured B] [TensorMeasured B] [LengthComplete B]
    (j : TFun A B) (hs : (ofCategory A).AllSplit) :
    SectionDescent j

end Amal
end OAI.Probability.Langlands

