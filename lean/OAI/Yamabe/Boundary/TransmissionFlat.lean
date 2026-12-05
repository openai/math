module
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.TorusCap.Hexagonal.Basic
public import OAI.Yamabe.Boundary.CollarDerivatives
public import OAI.Yamabe.Manifolds.Bundle.SobolevSpace
public import OAI.Yamabe.Manifolds.FramedBundle.Sections

namespace OAI

/-!
Model operator on the flat product collar.
-/

noncomputable section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

@[expose] public section

namespace Yamabe.Boundary.Transmission

open TorusCap Manifolds Filter Topology

variable {X E F : Type}
  [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Constant-coefficient first order homogeneous operator. -/
def flatD (σ : Fin 4 → E →L[ℝ] F) (s : Side)
    (f : TorusCylinder → E) (z : TorusCylinder) : F :=
  σ 0 (dn s f z) + ∑ i : Fin 3, σ i.succ (dt s f (Hexagonal.e i) z)

/-- Negative Clifford identity. -/
def CliffordRelation (σ : Fin 4 → E →L[ℝ] F) (τ : Fin 4 → F →L[ℝ] E) : Prop :=
  ∀ i j v, τ i (σ j v) + τ j (σ i v) =
    if i = j then -(2:ℝ) • v else 0

local notation "T" => UnitAddTorus (Fin 3)

/-- A local operator modeled on `flatD` near the seam. -/
structure Flat (σ : Fin 4 → E →L[ℝ] F)
    (t : Tube X T) (V : FramedVectorBundle X T E) (W : FramedVectorBundle X T F) {m : ℕ}
    (D : V.bundle.SobolevSections (m+1) →L[ℝ] W.bundle.SobolevSections m) : Prop where
  isLocal (u : V.bundle.SobolevSections (m+1)) (x : X) :
    (u : X → E) =ᶠ[𝓝 x] 0 → D u x = 0
  formula : ∃ δ : ℝ, 0 < δ ∧
    ∀ (u : V.bundle.SobolevSections (m+1)) (z : TorusCylinder), z ∈ t.domain → |z.1| < δ →
      W.inTubeFrame t (D u) z = flatD σ t.side (V.inTubeFrame t u) z

end Yamabe.Boundary.Transmission

end

end

end OAI
