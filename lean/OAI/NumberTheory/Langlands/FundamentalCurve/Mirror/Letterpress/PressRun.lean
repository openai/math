module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Lane.TollLane
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Skylift.SkyliftTensor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Skylift.Display

/-! The printing skylift. -/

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


abbrev press (w : Tree) :
    Skylift p.hub (fun i => w.choice (Fin (r.tray i).n))
      (fun i => w.eval (X i)) (w.eval z) :=
  ⟨_,fun i => w.grade (p.G i), p.pivot.word w⟩

variable (r) in
abbrev key (w : Tree) := fun i => r.key i w

abbrev cell (w : Tree) := (press p w).cell (key r w)

lemma cell_eq : cell p = p.cell := by
  funext w l
  exact (press p w).part (key r w) {l}

lemma branch [TensorRightExact D] (w v : Tree) (l) :
    cell p (w.pair v) l = (cell p w (l ∘ Sum.inl)).tensor (cell p v (l ∘ Sum.inr)) := by
  refine (press p w).cell_pair (press p v) _ _ (key r (w.pair v)) _ _ _ (fun i a b => ?_)
  erw [funext_iff,Sum.forall,funext_iff,funext_iff]
  rfl


variable (τ : BaseToll Λ) [Fintype Λ]

def Weighed : Prop := ∀ w, (press p w).Balanced (key r w) (wordToll τ w)

end Letterpress

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
