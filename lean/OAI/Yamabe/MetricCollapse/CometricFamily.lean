module

public import OAI.Yamabe.Manifolds.Riemannian.Metric
public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
The background cometric contracts at a polynomial rate. Rank-one exponential terms collapse
selected vertical directions. Local decompositions record where a strictly positive exponent
is present.
-/

namespace OAI

@[expose] public noncomputable section

namespace Yamabe.MetricCollapse

open Manifolds Filter Topology
open scoped Yamabe.NormedInstances

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Candidate cometric. -/
abbrev Cometric (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E →L[ℝ] ℝ) →L[ℝ] E

namespace Cometric

def push (L : E →L[ℝ] F) (q : Cometric E) : Cometric F :=
  L ∘L q ∘L (ContinuousLinearMap.compL ℝ E F ℝ).flip L

def pull (L : E →L[ℝ] F) (q : Cometric F) : Cometric E :=
  q.push L.inverse

def cross (q : Cometric E) (r : Cometric F) : Cometric (E × F) :=
  q.push (.inl ℝ E F) + r.push (.inr ℝ E F)

def rankOne (v : E) : Cometric E :=
  (ContinuousLinearMap.apply ℝ ℝ v).smulRight v

def metric (q : Cometric E) : Gram E := q.inverse

structure PositiveSemidefinite (q : Cometric E) : Prop where
  symm (u v : E →L[ℝ] ℝ) : u (q v) = v (q u)
  nonneg (u : E →L[ℝ] ℝ) : 0 ≤ u (q u)

structure PositiveDefinite (q : Cometric E) : Prop where
  symm (u v : E →L[ℝ] ℝ) : u (q v) = v (q u)
  pos {u : E →L[ℝ] ℝ} : u ≠ 0 → 0 < u (q u)

end Cometric

abbrev CometricFamily (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℕ → ℝ → Cometric E

namespace CometricFamily

def push (L : E →L[ℝ] F) (s : CometricFamily E) : CometricFamily F :=
  fun N t => (s N t).push L
def pull (L : E →L[ℝ] F) (s : CometricFamily F) : CometricFamily E :=
  fun N t => (s N t).pull L
def cross (s : CometricFamily E) (r : CometricFamily F) : CometricFamily (E × F) :=
  fun N t => (s N t).cross (r N t)

def metric (s : CometricFamily E) (N : ℕ) : Gram E := (s N 1).metric

def rescale (a : ℝ) (s : CometricFamily E) : CometricFamily E := fun N t => s N (t * a)
def freeze (s : CometricFamily E) : CometricFamily E := fun _ => s 0

/-- Background, possibly including a stretch term (d > 0). -/
def backgroundTerm (q : Cometric E) (d : ℝ) : CometricFamily E :=
  fun N t => (t / (1 + N * d) ^ 2) • q

/-- Exponential growth in a vertical direction. -/
def exponentialTerm (v : E) (a b : ℝ) : CometricFamily E :=
  fun N t => ((Real.exp (2 * N * t * b) - 1) * a) • Cometric.rankOne v

end CometricFamily

/-- Positive definite at N = 0. -/
def InitiallyPositive (s : CometricFamily E) : Prop := (s 0 1).PositiveDefinite

variable {X : Type} [TopologicalSpace X] [Space X] [Model X E]
  {Y : Type} [TopologicalSpace Y] [Space Y] [Model Y F]

variable (X) in
abbrev FamilyField := X → CometricFamily (TangentFiber X)

namespace FamilyField

def pull (f : X → Y) (s : FamilyField Y) : FamilyField X :=
  fun x => (s (f x)).pull (diff f x)

def cross (s : FamilyField X) (r : FamilyField Y) : FamilyField (X × Y) :=
  fun x => (s x.1).cross (r x.2)

def metric (s : FamilyField X) (N : ℕ) : Riemannian X :=
  fun x => (s x).metric N

def rescale (a : X → ℝ) (s : FamilyField X) : FamilyField X :=
  fun x => (s x).rescale (a x)
def freeze (s : FamilyField X) : FamilyField X :=
  fun x => (s x).freeze

end FamilyField

/-- Locally constant along V-directions. -/
def ConstantAlong (V : Submodule ℝ E) {α : Type} (f : E → α) (x : E) : Prop :=
  ∀ᶠ p : E × E in 𝓝 (x, x), p.2 - p.1 ∈ V → f p.2 = f p.1

/-- Allowed coordinate change: affine along V, taking V directions onto W directions. -/
structure VerticalChange (V : Submodule ℝ E) (W : Submodule ℝ F)
    (f : E → F) (x : E) : Prop where
  localDiffeomorphismAt : LocalDiffeomorphismAt ⊤ f x
  constantAlong_remainder : ConstantAlong V (fun y => f y - diff f x y) x
  image : (diff f x) '' (V : Set E) = (W : Set F)

/-- Local decomposition of a cometric family. When the last argument holds, at least one
nonzero vertical direction occurs with a strictly positive exponential rate. -/
inductive LocalDecomposition (V : Submodule ℝ E) : FamilyField E → E → Prop → Prop
  | backgroundTerm {x : E} {q : E → Cometric E} {d : E → ℝ}
      (sq : SmoothAt ⊤ q x) (sd : SmoothAt ⊤ d x)
      (fq : ConstantAlong V q x) (fd : ConstantAlong V d x)
      (pq : ∀ᶠ y in 𝓝 x, (q y).PositiveSemidefinite)
      (pd : ∀ᶠ y in 𝓝 x, 0 ≤ d y) :
      LocalDecomposition V (fun y => CometricFamily.backgroundTerm (q y) (d y)) x False
  | exponentialTerm {x v : E} {a b : E → ℝ} {p : Prop}
      (hv : v ∈ V)
      (sa : SmoothAt ⊤ a x) (sb : SmoothAt ⊤ b x)
      (fa : ConstantAlong V a x) (fb : ConstantAlong V b x)
      (pa : 0 < a x)
      (pb : ∀ᶠ y in 𝓝 x, 0 ≤ b y)
      (hot : p → v ≠ 0 ∧ 0 < b x) :
      LocalDecomposition V (fun y => CometricFamily.exponentialTerm v (a y) (b y)) x p
  | add {x : E} {s r : FamilyField E} {p q : Prop}
      (hs : LocalDecomposition V s x p) (hr : LocalDecomposition V r x q) :
      LocalDecomposition V (s + r) x (p ∨ q)
  | transfer {x : E} {s r : FamilyField E} {p q : Prop}
      (hs : LocalDecomposition V s x p) (he : r =ᶠ[𝓝 x] s) (hp : q → p) :
      LocalDecomposition V r x q

def DecomposableAt (s : FamilyField X) (x : X) (hot : Prop) : Prop :=
  ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G)
    (_ : FiniteDimensional ℝ G) (f : G → X) (y : G) (V : Submodule ℝ G),
    f y = x ∧ LocalDiffeomorphismAt ⊤ f y ∧ LocalDecomposition V (s.pull f) y hot

def RegularFamily (s : FamilyField X) : Prop :=
  ∀ x, InitiallyPositive (s x) ∧ DecomposableAt s x False

end Yamabe.MetricCollapse

end

end OAI
