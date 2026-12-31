module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Letterpress.PressRun
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Skylift.Tableau
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Skylift.Axis

/-! Axis compatibility makes our tableaux into a coil. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle ED Code Torsion Filter Topology
open Matrix
open scoped Ac Space
set_option autoImplicit false
open Var
open scoped Classical

namespace Letterpress

variable {M : ModeAlg} {N C D : Ac.{0}}
variable [Tensor N] [Tensor C] [Abel C] [Tensor D] [Abel D]
variable [Measured C] [TensorMeasured C] [Measured D]
variable {S : Stage M N C} {Λ I : Type} {U : UFrame I}
variable {X : I → C} {r : Negative S X Λ} {z : D} (p : Print U r z)

variable [Fintype Λ] [TensorMeasured D]
variable [LengthComplete C] [Space C] [Space D] [SpaceTensor D]
variable [Phases] [Division] [TorsionData]
variable {τ : BaseToll Λ}

variable {p} [PhaseLaws] [UnaryLaws]
variable {c : ∀ w i, Scene Λ w (w.eval (X i))}

lemma coil
    (vc : ∀ w i, Glass.Valid (wordToll τ w) (c w i))
    (pair : ∀ w v i, Scene.Pair (c w i) (c v i) (c (w.pair v) i))
    {b : ∀ w l, Bundle (Lane w) (cell p w l).obj} {F : Coil z}
    (t : ∀ w, (press p w).Tableau (key r w) (wordToll τ w) (c w) (b w) (F w)) :
    F.Valid := by
  have idle w : (press p w).Idle (c w) := (press p w).idle (vc w)
  refine ⟨fun w => (t w).zero, fun w => (t w).coordinates,
    fun w => (t w).iso _,?_,?_⟩
  · intro w v q h x
    exact Skylift.axis (pair w v) (idle w) (idle v) (t w) (t v) (t (w.pair v))
      (branch p w v) (p:=Lane.join q 0) (.inl ⟨h,rfl,rfl,rfl⟩) x
  · intro w v q h x
    exact Skylift.axis (pair w v) (idle w) (idle v) (t w) (t v) (t (w.pair v))
      (branch p w v) (p:=Lane.join 0 q) (.inr ⟨h,rfl,rfl,rfl⟩) x

end Letterpress

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
