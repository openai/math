module

public import OAI.NumberTheory.Langlands.LatticeModifications.World
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Button
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SamplingTriangular

/-!
# Native slice ABI for the sampler

The central moving coordinates are Teichmüller buttons; spectator
coordinates are scaled vectors. The displayed *site* should be defined
on the wide disk too, allowing the polynomial pair test even across the
vector cutoff. We need the curve lift condition only on the smaller disk
(valid display). In particular the site need not be realizable in the
model over the wide disk.

These conditions are independent of marking labels. They are tested through
all sufficiently large absolute depths, after choosing scales.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

section Pair
variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Pair test on a disk, in coordinates divided by its scale.
Triangularity can use any rank function, not necessarily injective.
`Q` encodes the Frobenius power cleared by the polynomial. -/
structure Sieve (ι K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] where
  Q : ℕ
  pos : 0 < Q
  f : ι → MvPolynomial (ι ⊕ ι) (unitBall K)
  rank : ι → ℕ

namespace Sieve

def run (s : Sieve ι K) (x y : ι → unitBall K) (i : ι) : unitBall K :=
  (s.f i).eval (Sum.elim x y)

def Monic (s : Sieve ι K) : Prop :=
  ∀ i x y y', (∀ j, s.rank j < s.rank i → ‖y j - y' j‖ < 1) →
    ‖(s.run x y i - y i ^ s.Q) - (s.run x y' i - y' i ^ s.Q)‖ < 1

end Sieve

/-- Triangular-polynomial detection of matching through any prescribed
finite depth, on disks of each positive depth `a`. -/
def PairTest (rel : ℝ → (ι → unitBall K) → (ι → unitBall K) → Prop) : Prop :=
  ∀ {a : ℝ}, 0 < a → ∀ α : unitBall K, ‖α‖ = Real.exp (-a) →
    ∀ D : ℝ, ∃ s : Sieve ι K, s.Monic ∧
      ∀ t ∈ Set.Icc a D, ∀ x y, rel t (α • x) (α • y) ↔
        ∀ i, ‖s.run x y i‖ ≤ Real.exp (-(s.Q * (t-a)))

end Pair

namespace World

open AlgebraicGeometry.Langlands

open Wall Wall.Scene
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {C : Scene S F} {σ X : Type} (W : World C σ X)

abbrev Index (S : Shape R) (σ : Type) := S.Rung ⊕ σ

abbrev Dial (S : Shape R) (F : FieldOver R.toGround) (σ : Type) := F.Vec (Index S σ)

def Wide (z : Dial S F σ) : Prop := ∀ i, ‖z i‖ < 1

def ValidDial (τ : F.Vec σ) (z : Dial S F σ) : Prop :=
  Wide z ∧ ∀ i, ‖z (.inr i)‖ < ‖τ i‖

/-- Occurrence family over a dial; tested only on valid dials. -/
structure Display (C : Scene S F) (σ X : Type) where
  frame : Dial S F σ → C.Framed
  vec : Dial S F σ → F.Vec σ
  site : Dial S F σ → X

structure Harmonious (τ : F.Vec σ) (p : Display C σ X) : Prop where
  has {z} : ValidDial τ z → W.has (p.frame z) (p.vec z) (p.site z)
  lift {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      (z : F.FlatVec (Index S σ) A) (hz : ∀ i, ‖z i‖ < 1)
      (hz' : ∀ i, ‖z (.inr i)‖ < ‖τ i‖) :
    W.allows (fun v => p.site (z.atPt v)) ∧
      ∃ a : C.FlatArc A, ∃ w : F.FlatVec σ A, w.Still ∧
        ∀ v, a.eval v = p.frame (z.atPt v) ∧ w.atPt v = p.vec (z.atPt v)

def Base (x : C.Framed) (y : X) : Prop :=
  (∃ s : ℝ, 0 < s ∧ C.Near (.const s) x.strings (W.strings y)) ∧
    ∃ a w, W.has a w y ∧ ∀ i, ‖w i‖ < 1

structure Poses (τ : F.Vec σ) (p : Display C σ X) (t : ℝ) (p' : Display C σ X) : Prop where
  ok : W.Harmonious τ p'
  site {z} : ValidDial τ z → W.near t (p.site z) (p'.site z)
  frame {z} : ValidDial τ z →
    Tune.Near (.const (t/2)) (Tune.ofFramed (p.frame z)) (Tune.ofFramed (p'.frame z))
  vec {z} : ValidDial τ z → ∀ i, ‖p.vec z i - p'.vec z i‖ ≤ Real.exp (-(t/2))

/-- Interface for a display centered at `x`, with lifting properties
required for native tests of depth greater than `B`. -/
structure Polar (τ : F.Vec σ) (B : ℝ) (x : C.Framed) (p : Display C σ X) : Prop where
  frame {z} : ValidDial τ z → p.frame z = x.button (z ∘ Sum.inl)
  vec {z} : ValidDial τ z → ∀ i, z (.inr i) = τ i * p.vec z i
  has {z} : ValidDial τ z → W.has (p.frame z) (p.vec z) (p.site z)
  foot {z t} : Wide z → 0 < t → (∀ i, ‖z i‖ ≤ Real.exp (-t)) →
    W.near t (p.site 0) (p.site z)
  cover {y} : W.Base x y → ∀ t, ∃ z, Wide z ∧ W.near t (p.site z) y
  check {z y t} : Wide z → W.Base x y → B < t → W.near t (p.site z) y → ValidDial τ z
  pose {z t y} : ValidDial τ z → B < t → W.near t (p.site z) y →
    ∃ p', W.Poses τ p t p' ∧ p'.site z = y
  test : PairTest fun t z z' => W.near t (p.site z) (p.site z')

def WithPolars : Prop :=
  ∃ τ, (∀ i, τ i ≠ 0) ∧ ∃ B, ∀ x, ∃ p, W.Polar τ B x p

end World
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
