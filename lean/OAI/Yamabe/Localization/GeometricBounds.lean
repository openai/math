module

public import OAI.Yamabe.Localization.HybridGeometry
public import OAI.Yamabe.Monopole.AlmostKahlerValidDef
public import OAI.Yamabe.Manifolds.Riemannian.Christoffel

namespace OAI

/-!
# Smoothness and bounds of base geometry
-/

set_option autoImplicit false
@[expose] public noncomputable section

open Set Filter Topology

namespace Yamabe.Localization

open Manifolds Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace HybridGeometry

venues X E
variable {P : Type} [TopologicalSpace P] [Space P]

/-- Validity at a point. This needn't be an open condition at zeros of `σ`. -/
structure RegularAt (b : HybridGeometry X) (o : Orientation X) (x : X) : Prop where
  g : b.g.SmoothMetricAt ⊤ x
  σ : SmoothAt ⊤ b.σ x
  almostKahler : 0 < b.σ x → TwistedAlmostKahler.Valid o b.g b.kahlerData x

def Regular (b : HybridGeometry X) (o : Orientation X) : Prop :=
  ∀ x, RegularAt b o x

structure RegularFamilyAt (o : Orientation X) (b : P → HybridGeometry X) (p : P) (x : X) : Prop where
  g : ((tangentBundle X).pull (@Prod.snd P X)).SmoothFiberMetricAt ⊤ (fun z => (b z.1).g z.2) (p, x)
  σ : SmoothAt ⊤ (fun z : P × X => (b z.1).σ z.2) (p, x)
  almostKahler : 0 < (b p).σ x →
    TwistedAlmostKahler.FrameValidity o (fun t => (b t).g) (fun t => (b t).kahlerData) p x

def RegularFamily (o : Orientation X) (b : P → HybridGeometry X) : Prop :=
  ∀ p x, RegularFamilyAt o b p x

/-- Pointwise quantitative bounds. B chosen first; C may depend on precision.
Only a *lower* bound for scalar curvature is needed, only where `σ<1`. -/
structure BoundAt (b : HybridGeometry X) (B C : ℝ) (x : X) : Prop where
  σ : b.σ x ∈ Icc (0:ℝ) 1
  dσ (v : E) : diff b.σ x v ^ 2 ≤ C ^ 2 * b.g x v v
  scalar : b.σ x < 1 → -C ≤ b.g.scalar x
  almostKahler : 0 < b.σ x → TwistedAlmostKahler.Bound B C (b.g x) (b.kahlerData x)

def Bound (b : HybridGeometry X) (B C : ℝ) : Prop :=
  ∀ x, BoundAt b B C x

section Projections
variable {b : HybridGeometry X} {o : Orientation X} {c : P → HybridGeometry X} {B C : ℝ}

section

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤]

lemma Regular.g (h : b.Regular o) : b.g.SmoothMetric ⊤ :=
  fun x => (h x).g

lemma Regular.σ (h : b.Regular o) : Smooth ⊤ b.σ :=
  fun x => (h x).σ

lemma Regular.almostKahler (h : b.Regular o) {x : X} (hx : 0 < b.σ x) :
    TwistedAlmostKahler.Valid o b.g b.kahlerData x :=
  (h x).almostKahler hx

lemma RegularFamily.g (h : RegularFamily o c) :
    ((tangentBundle X).pull (@Prod.snd P X)).SmoothFiberMetric ⊤ (fun z => (c z.1).g z.2) :=
  fun z => (h z.1 z.2).g

lemma RegularFamily.σ (h : RegularFamily o c) :
    Smooth ⊤ (fun z : P × X => (c z.1).σ z.2) :=
  fun z => (h z.1 z.2).σ

lemma RegularFamily.almostKahler (h : RegularFamily o c) {p : P} {x : X} (hx : 0 < (c p).σ x) :
    TwistedAlmostKahler.FrameValidity o (fun t => (c t).g) (fun t => (c t).kahlerData) p x :=
  (h p x).almostKahler hx

end

end Projections

end HybridGeometry
end Yamabe.Localization

end

end OAI
