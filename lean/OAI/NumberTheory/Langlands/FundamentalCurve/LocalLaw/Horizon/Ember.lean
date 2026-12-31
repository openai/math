module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Struts
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Wave

/-!
# Igniting the struts: background hypotheses

We break dependencies from compact Lie theory. Use the Casimir
count to prove `Smolders`; this carries the estimates and Fourier
expansion for a wave. Also need a local angular frame, encoded by
`Wind`. The algebraic angular identity for the coupled derivative
is `Jumps`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology Module LieAlg
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {J : Wheel G V} {B : Belt (Stage G)} {x : Stage G}
open scoped Analysis.Langlands.Frobenius

/-- Subexponential growth. -/
def Mild {ι : Type} (d f : ι → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |f i| ≤ C * Real.exp (d i * t)

/-- Estimates from positive Casimir scale. -/
structure Smoke (d : UDual G → ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ d X
  dim : Mild d (fun X => X.dim)
  diff (y : LieAlg G) : Mild d (fun X => ‖X.diff y‖)
  summable {t : ℝ} (p : 0 < t) : Summable (fun X => Real.exp (-(d X * t)))

/-- Scalar for Fourier inversion. -/
def litTrace (X : UDual G) (T M : X.Mat) :=
  (X.dim : ℝ) * (M * T).trace.re

structure Smolders [IsCompactLie G] (d : UDual G → ℝ) (f : ℝ → G → ℝ) : Prop
    extends Smoke d where
  row_mild {t} (ht : 0 < t) : Mild d (fun X => ‖row X (f t)‖)
  invert {s t} (hs : 0 < s) (ht : s < t) (g : G) :
    HasSum (fun X => Real.exp (-d X * (t-s)) * litTrace X (row X (f s)) (X.ρ g⁻¹))
      (f t g)

def Smolder : Prop :=
  ∀ (P : Factor) (f : ℝ → P.A → ℝ), Orbit P f → Smolders P.d f

def facing (i : Vertex) (x : Stage G) := exp (x i).2

def cap (X : UDual G) (i : Vertex) (x : Stage G) := X.ρ (facing i x)

def flap (X : UDual G) (i : Vertex) (x : Stage G) := X.ρ (facing i x)⁻¹

structure Fan (B : Belt (Stage G)) (x : Stage G) (X : UDual G) (i : Vertex) : Prop where
  silk : Silk (cap X i) x
  back : Silk (flap X i) x
  forward (u) : crank B (cap X i) x u = X.diff (u i).2 * cap X i x
  reverse (u) : crank B (flap X i) x u = -(flap X i x * X.diff (u i).2)

variable (G) in
def Blows (B : Belt (Stage G)) : Prop :=
  ∀ᶠ x in 𝓝 0, ∀ X i, Fan B x X i

def Wind : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsCompactLie G],
  ∃ B, Framed B ∧ Blows G B

/-- Vertex multiplier. -/
def baton (X : UDual G) (d : ℝ) (i : Vertex) (u : Stage G) :=
  X.diff (u i).2 + (d * (u i).1) • 1

/-- Variation operator. -/
def jump (X : UDual G) (d : ℝ) (i j : Vertex) (u : Stage G) (M : X.Mat) :=
  M * baton X d i u - baton X (d+1) j u * M

def Jumps : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {J : Wheel G V} {X : UDual G} {d : ℝ},
    Angular J → SquareLaw J X d → ∀ (g : G) (v : Vertex → V) (i j : Vertex),
    let z := cord (yaw J g) v
    let P := jump X d i j
    P (drift G v) 1 + ∑ a, ∑ b, ⟪z a,z b⟫ • P (axis G a) (P (axis G b) 1) = 0

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
