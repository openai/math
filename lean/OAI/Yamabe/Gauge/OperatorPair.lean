module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace

namespace OAI

@[expose] public section

noncomputable section

namespace Yamabe.Gauge

open Filter Topology

/-- A composable pair of bounded real operators.

Motivating case: `G` is the Lie algebra of a gauge group acting on a
configuration space `X`, tangent action `L`. `D` differentiates the
equations on `X` with values in `Y`.
-/
@[ext] structure OperatorPair (G X Y : Type*)
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  L : G →L[ℝ] X
  D : X →L[ℝ] Y

namespace OperatorPair

variable {G X Y : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

instance : TopologicalSpace (OperatorPair G X Y) :=
  TopologicalSpace.induced (fun P => (P.L,P.D)) inferInstance

variable (P : OperatorPair G X Y)

def augment (B : X →L[ℝ] G) : X →L[ℝ] Y × G := P.D.prod B

def Admissible (B : X →L[ℝ] G) : Prop :=
  IsCompactOperator (B.comp P.L - ContinuousLinearMap.id ℝ G)

def IsLeftInverse (B : X →L[ℝ] G) : Prop := ∀ g, B (P.L g) = g

variable {G' X' Y' : Type*}
    [NormedAddCommGroup G'] [NormedSpace ℝ G']
    [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

/-- Strict intertwining isomorphism. -/
structure Iso (Q : OperatorPair G' X' Y')
    (x : X ≃L[ℝ] X') (y : Y ≃L[ℝ] Y') (g : G ≃L[ℝ] G') : Prop where
  gauge : ∀ u, Q.L (g u) = x (P.L u)
  eqn : ∀ v, Q.D (x v) = y (P.D v)

/-- Equality modulo compact operators. -/
structure AgreeModuloCompact (Q : OperatorPair G X Y) : Prop where
  gauge : IsCompactOperator (P.L - Q.L)
  eqn : IsCompactOperator (P.D - Q.D)

def segment (Q : OperatorPair G X Y) (t : ℝ) : OperatorPair G X Y :=
  ⟨(1 - t) • P.L + t • Q.L, (1 - t) • P.D + t • Q.D⟩

/-- Pick a map continuously satisfying `p` wherever possible,
if there is such a global choice. -/
def continuousChoice {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [Nonempty B] (p : A → B → Prop) : A → B :=
  Classical.epsilon fun f : A → B => ∀ a, (∃ b, p a b) → p a (f a) ∧ ContinuousAt f a

/-- Universally chosen augmentation, continuous and admissible wherever an admissible
augmentation exists. -/
def gaugeFixing : X →L[ℝ] G :=
  continuousChoice (fun L B => IsCompactOperator (B.comp L - ContinuousLinearMap.id ℝ G : G →L[ℝ] G)) P.L

/-- Universally chosen lift, continuous and a left inverse wherever a left inverse exists. -/
def leftInverse : X →L[ℝ] G := continuousChoice (fun L B => ∀ g, B (L g) = g) P.L

def gaugeFixed : X →L[ℝ] Y × G := P.augment P.gaugeFixing

end OperatorPair

end Yamabe.Gauge

end

end

end OAI
