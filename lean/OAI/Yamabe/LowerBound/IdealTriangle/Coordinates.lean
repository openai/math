module

public import Mathlib.Basic.Sign.Basic
public import OAI.Yamabe.Surgery.Klein.Basic
public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism

/-!
Coordinate changes between the Klein disk and upper half-plane and the required
parametrization of a pants panel.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.LowerBound.IdealTriangle
open Real Set Filter Topology
open Yamabe.Surgery.Klein Yamabe.Manifolds

local notation "B" => ℝ × ℝ
local notation "I" => Fin 3

/-- Barycentric coordinates (sum = 3). -/
def barycentric (i : I) (x : B) : ℝ := 1 + q i x

/-- Lorentz square in barycentric coordinates. -/
def lorentzSq (x : B) : ℝ :=
  barycentric 0 x * barycentric 1 x + barycentric 1 x * barycentric 2 x + barycentric 2 x * barycentric 0 x

/-- Open disk for the ideal triangle model. Contains the old disk `D`. -/
def kleinDisk : Set B := {x | 0 < lorentzSq x}

/-- Upper half-plane coordinates in cusp form `(p,t)`; domain bigDisk,
image p>0. Vertex i is at p=0. Adjacent sides i+1 and i−1 have
respectively t=1/4 and t=−1/4. -/
def cuspCoordinates (i : I) (x : B) : B :=
  let b := barycentric (i+1) x
  let c := barycentric (i-1) x
  (2*(b+c) / √(lorentzSq x), (c-b)/(4*(b+c)))

def slope (w : B) : ℝ := w.1^2 / (4 + w.1^2*(3/4 + 4*w.2^2))

/-- Inverse to `upper`, smoothly extending up to p=0. -/
def fromCuspCoordinates (i : I) (w : B) : B :=
  fromEdgeCoords i (2 - 3*slope w) (-12*slope w*w.2)

def vertex (i : I) := fromEdgeCoords i 2 0

/-- Hyperbolic reflection in side i, in the ideal model. -/
def mirror (i : I) (x : B) : B :=
  fromEdgeCoords i (-1 - 3 * barycentric i x / (3 + 2 * barycentric i x)) (3 * z i x / (3 + 2 * barycentric i x))

/-- Hyperbolic metric written in upper coordinates. -/
def cuspInnerProduct (w u v : B) : ℝ :=
  u.1*v.1/w.1^2 + w.1^2*u.2*v.2

/-- Old hexagon minus positive edges. -/
def panelCore : Set B := {x | ∀ i, -1 ≤ q i x ∧ q i x < 1}

/-- PanelParametrization from old hexagon to ideal triangle. Immersion extending to
both sides of each negative edge, mapping it to the corresponding ideal
edge. Exact collar coordinates near positive edges, including collapsing
each positive edge to a single ideal vertex. -/
structure PanelParametrization (f : B → B) : Prop where
  localDiffeomorphismAt {x : B} (hx : x ∈ panelCore) : LocalDiffeomorphismAt ⊤ f x
  mem_kleinDisk {x : B} (hx : x ∈ panelCore) : f x ∈ kleinDisk
  preserves_side {x : B} (hx : x ∈ panelCore) (i : I) :
    ∀ᶠ y in 𝓝 x, SignType.sign (barycentric i (f y)) = SignType.sign (barycentric i y)
  cuff : ∃ r > 0, ∀ i {x : B}, x ∈ hex → (toCuff i x).1 < r →
    f =ᶠ[𝓝 x] fromCuspCoordinates i ∘ toCuff i

/-- PanelParametrization also intertwining reflections, so it doubles smoothly. -/
structure SymmetricParametrization (f : B → B) : Prop extends PanelParametrization f where
  seam {x : B} (hx : x ∈ panelCore) (i : I) (hi : q i x = -1) :
    f ∘ reflect i =ᶠ[𝓝 x] mirror i ∘ f

end Yamabe.LowerBound.IdealTriangle

end

end

end OAI
