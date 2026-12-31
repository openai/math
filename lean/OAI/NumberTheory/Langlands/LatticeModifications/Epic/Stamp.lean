module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate
public import OAI.CategoryTheory.Langlands.ReductionTail

/-!
# Stamping poses onto ambient passive cuts
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic
open Mirror
open scoped Ac

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]

/-- Shipping low-level windows onto raw ambient. The low-level orientation
is opposite that of the ambient cuts. -/
structure Stamp (g : Gear) (B : g.N) (X : FB C) where
  sp : Sb (win g.c.W X) → g.c.Cut B
  sp_ker (t : ℝ) : sp (Depths.K t _) = Depths.D t _
  factor : ℝ
  pos : 0 < factor
  gap_sp (s t) : gap (sp s) (sp t) = factor * gap t s

namespace Stamp

open CategoryTheory.Langlands

structure Shifts {g : Gear} {B : g.N} {X : FB C} (σ : Stamp g B X) : Prop where
  tau : ∀ t S, σ.sp ((tau t _).push S) = (tau t _).pull (σ.sp S)

variable [LengthComplete C] [GenericSeed.{0}]
variable {g : Gear} {B B' B'' : g.N} {X Y Z : FB C}
variable (σ : Stamp g B X)

/-- Reducing a generic-fiber cut in the gear window. -/
def red (s : Sb (gen C X)) : g.c.Cut B :=
  σ.sp (genRed g.c.W s)

/-- Sufficient raw rectangular link for blending matching poses. -/
structure Weaves (τ : Stamp g B' Y) (υ : Stamp g B'' Z)
    (m : Sb (gen C X) → Sb (gen C Y) → Sb (gen C Z)) (f : Mor (B ⊗ₒ B') B'') : Prop where
  left (s t) : g.c.Leads (g.g.rect (σ.red s) ⊤) f (υ.red (m s t))
  right (s t) : g.c.Leads (g.g.rect ⊤ (τ.red t)) f (υ.red (m s t))

end Stamp

end OAI.NumberTheory.Langlands.LatticeModifications.Epic
