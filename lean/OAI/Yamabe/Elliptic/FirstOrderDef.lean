module

public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Manifolds.Model
public import OAI.Yamabe.Manifolds.Bundle.VectorBundle

namespace OAI

/-!
# First-order differential operators

`FirstOrder P Q D σ` expresses that the (unbundled) operator `D` on (unbundled)
sections is a real-linear differential operator of order ≤ 1 from the vector
bundle `P` to the vector bundle `Q`, with (unbundled) real symbol `σ`.

The condition is local: at every point the operator maps smooth sections to
smooth sections and satisfies additivity and the first-order Leibniz formula
on C¹ sections. In the usual setting (finite-dimensional,
smooth manifold and bundles) this suffices to characterize `D` on C¹ germs, show that `σ`
is bilinear on fibers, and prove smoothness of coefficients in local frames.

`FirstOrderFamily(On)` adds smooth dependence on parameters, tested on fixed smooth
sections.
-/

@[expose] public section
noncomputable section

set_option maxSynthPendingDepth 8

namespace Yamabe.Elliptic

open Manifolds
open Filter Set
open scoped Topology NormedInstances

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- First-order differential operator with symbol `σ`, convention
`D(fu) = f D u + σ(df)(u)` (no imaginary unit).
Assumptions apply to germs. -/
structure FirstOrder (P : VectorBundle X V) (Q : VectorBundle X W)
    (D : (X → V) → X → W)
    (σ : X → (E →L[ℝ] ℝ) → V → W) : Prop where
  smooth {x : X} {u : X → V} :
    P.SmoothSectionAt ⊤ u x → Q.SmoothSectionAt ⊤ (D u) x
  add {x : X} {u v : X → V} :
    P.SmoothSectionAt 1 u x → P.SmoothSectionAt 1 v x →
    D (u + v) x = D u x + D v x
  leibniz {x : X} {f : X → ℝ} {u : X → V} :
    SmoothAt 1 f x → P.SmoothSectionAt 1 u x →
    D (f • u) x = f x • D u x + σ x (diff f x) (u x)

variable {T : Type*} [TopologicalSpace T] [Space T]

/-- Family of first-order differential operators depending smoothly on
parameters in `s`. Smoothness is tested by applying to fixed smooth germs. -/
structure FirstOrderFamilyOn (P : VectorBundle X V) (Q : VectorBundle X W)
    (D : T → (X → V) → X → W)
    (σ : T → X → (E →L[ℝ] ℝ) → V → W)
    (s : Set T) : Prop where
  op {t : T} : t ∈ s → FirstOrder P Q (D t) (σ t)
  smooth {t : T} : t ∈ s → ∀ {x : X} {u : X → V}, P.SmoothSectionAt ⊤ u x →
    (Q.pull Prod.snd).SmoothSectionWithin ⊤ (fun z => D z.1 u z.2) (s ×ˢ univ) (t,x)

/-- Family of first-order differential operators depending smoothly on
parameters. -/
abbrev FirstOrderFamily (P : VectorBundle X V) (Q : VectorBundle X W)
    (D : T → (X → V) → X → W)
    (σ : T → X → (E →L[ℝ] ℝ) → V → W) : Prop :=
  FirstOrderFamilyOn P Q D σ univ

end Yamabe.Elliptic

end

end

end OAI
