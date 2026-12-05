module

public import OAI.Yamabe.Surgery.ProductGeometry.ShearCylinder
public import OAI.Yamabe.Manifolds.Model
public import OAI.Yamabe.Manifolds.Alternating.Forms
public import OAI.Yamabe.Manifolds.TorusCharts

namespace OAI

/-!
# Symplectic seam shears: definitions
-/

noncomputable section
namespace Yamabe.Surgery.ProductGeometry

open Set Filter Manifolds
open scoped Topology
open scoped Classical

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Shear

@[expose] public def reaches (V : X → E) (tx : ℝ × X) (y : X) : Prop :=
  ∃ γ : ℝ → X, γ 0 = tx.2 ∧ γ tx.1 = y ∧
    ∀ t ∈ uIcc 0 tx.1, ∀ᶠ s in 𝓝 t, SmoothAt 1 γ s ∧ diff γ s 1 = V (γ s)

/-- Germ of the flow. Behavior far from time zero not used. -/
@[expose] public def flow (V : X → E) (tx : ℝ × X) : X :=
  if h : ∃ y, reaches V tx y then Classical.choose h else tx.2

variable (w : X → Alternating E ℝ 2) (a : X → UnitAddCircle)

public lemma flow_zero (V : X → E) (x : X) : flow V (0,x) = x := by
  unfold flow
  split
  · rename_i h
    obtain ⟨_, h0, h1, -⟩ := Classical.choose_spec h
    exact h1.symm.trans h0
  · rfl

/-- Negative symplectic gradient of a circle-valued function. -/
@[expose] public def field (x : X) : E :=
  Classical.epsilon (fun v => ∀ u, w x ![v,u] = -(diff a x u))

@[expose] public def hflow : ℝ × X → X := flow (field w a)

end Shear

@[expose] public def shear (w : X → Alternating E ℝ 2) (a : X → UnitAddCircle)
    (z : Collar X) : Collar X :=
  ((z.1.1, z.1.2 + a z.2), Shear.hflow w a (z.1.1, z.2))

public lemma shear_fst (w : X → Alternating E ℝ 2) (a : X → UnitAddCircle) (z : Collar X) :
    (shear w a z).1.1 = z.1.1 := rfl

public lemma shear_zero (w : X → Alternating E ℝ 2) (a : X → UnitAddCircle)
    (z : UnitAddCircle) (x : X) :
    shear w a ((0,z),x) = ((0,z+a x),x) := by
  simp [shear, Shear.hflow, Shear.flow_zero]

end Yamabe.Surgery.ProductGeometry

end

end OAI
