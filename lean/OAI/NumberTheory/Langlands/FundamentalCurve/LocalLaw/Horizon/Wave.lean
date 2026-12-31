module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.AngularAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Row
public import OAI.NumberTheory.Langlands.UDual.CompactCasimir

/-!
# Waves and rods

Interfaces for the real contact proof. The triangle stage uses a rod
kernel (the average of waves), with spectral and angular identities in
a simple group.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology
open scoped RealInnerProductSpace Analysis.Langlands.Frobenius

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Decay of a wave. -/
structure Spectrum (d : UDual G → ℝ) (f : ℝ → G → ℝ) : Prop where
  continuous {t} (ht : 0 < t) : Continuous (f t)
  decay (X) {s t} (hs : 0 < s) (ht : s ≤ t) :
    row X (f t) = Real.exp (-d X * (t-s)) • row X (f s)

/-- Crossing bound and tendency to one. -/
structure Shell (f : ℝ → G → ℝ) : Prop where
  crossing {t a} (ht : 0 < t) (ha : 0 < a) (x : G) :
    Real.exp (-a) * f (t+2*a) x ≤ f t x
  far {ε : ℝ} (he : 0 < ε) : ∀ᶠ t in atTop, ∀ x : G, |f t x - 1| ≤ ε

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- Distance between radii with logs s < t. -/
def rod (f : ℝ → G → ℝ) (s t : ℝ) (x y : G) :=
  Real.exp t / f (t-s) (x⁻¹*y)

structure Rods (f : ℝ → G → ℝ) : Prop where
  lower {s t} (h : s < t) (x y : G) : Real.exp t - Real.exp s ≤ rod f s t x y
  diag {s t} (h : s < t) (x : G) : rod f s t x x = Real.exp t - Real.exp s
  triangle {s t u} (h : s < t) (k : t < u) (x y z : G) :
    rod f s u x z ≤ rod f s t x y + rod f t u y z

/-- Data for the orbit after focusing on one simple factor. -/
structure Factor where
  A : Type
  [group : Group A]
  [top : TopologicalSpace A]
  [compactLie : IsCompactLie A]
  [connected : ConnectedSpace A]
  [simple : LieAlgebra.IsSimple ℝ (LieAlg A)]
  V : Type
  [normed : NormedAddCommGroup V]
  [inner : InnerProductSpace ℝ V]
  [complete : CompleteSpace V]
  [nontrivial : Nontrivial V]
  j : LieAlg A →ₗ[ℝ] (V →L[ℝ] V)
  ne_zero : j ≠ 0
  angular : Angular j
  d : UDual A → ℝ
  nonneg : ∀ X, 0 ≤ d X
  scale : ∃ c : ℝ, 0 < c ∧ ∀ X, d X * (d X+1) = c * X.casimir

attribute [instance] Factor.group Factor.top Factor.compactLie Factor.connected Factor.simple
  Factor.normed Factor.inner Factor.complete Factor.nontrivial

structure Orbit (P : Factor) (f : ℝ → P.A → ℝ) : Prop extends Spectrum P.d f where
  square (X) {t} (ht : 0 < t) (h : row X (f t) ≠ 0) : SquareLaw P.j X (P.d X)

def Factor.Rigid (P : Factor) : Prop :=
  (∃ σ : SU2 →ₜ* P.A, Function.Surjective σ) ∧
  (∀ X, SquareLaw P.j X (P.d X) → P.d X = (X.dim - 1 : ℝ)/2)

/-- Rigidity via following equality of rods. -/
def Rigidity : Prop :=
  ∀ (P : Factor) (f : ℝ → P.A → ℝ), Orbit P f → Rods f → P.Rigid

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
