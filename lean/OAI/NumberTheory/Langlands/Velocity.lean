module

import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreAffine

public import OAI.NumberTheory.Langlands.CLaws
public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.NumberTheory.Langlands.Tits.TitsDefs

/-!
# Velocities of formal lattices

API for Paper 1, Theorems calculus:velocity and calculus:velocities.
Assume `[VelocityKit]` (like `[GenericKit]`, at the same universe as Ac).

* `LForm.velocity L`: isometry of square-integrable score space onto
  directions at infinity (with speed) of the metric completion.
* `CForm.advance x F`: move along F from base x, time one.
* `advance_le`, `le_advance`: concrete characterizations as a join
  and as a meet. These work for unbounded square-integrable scores
  as well as the original bounded case.
* Advance works on the entire d₁ completion, not just cells of forms.

We use total units, including for zero-rank.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac
open EBT

universe u

section

variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
open CForm

structure VelocityData (P : FG C) where
  advance : CForm P → Score2 (Sb P) → CForm P
  cont : Continuous (Function.uncurry advance)
  advance_le (x y : CForm P) (F : Score2 (Sb P)) :
    advance x F ≤ y ↔ ∀ t : ℝ,
      restrict (F.ge t).incl_monic (eshift x t) ≤ restrict (F.ge t).incl_monic y
  le_advance (x y : CForm P) (F : Score2 (Sb P)) :
    y ≤ advance x F ↔ ∀ t : ℝ,
      project (F.gt t).proj_epic y ≤ project (F.gt t).proj_epic (eshift x t)
  velocity (L : LForm P) : Score2 (Sb P) ≃ᵢ Tits L.Cell
  ray_val (L : LForm P) (x : L.Cell) (F : Score2 (Sb P)) (t : ℝ) :
    ((velocity L F).ray x t).val = advance x.val (F.scale t)
  displacement_ray_one (L : LForm P) (x : L.Cell) (F : Score2 (Sb P)) :
    displacement x ((velocity L F).ray x 1) = F.law

end

/-- API for the velocities theorem. -/
class VelocityKit : Prop where
  ex [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    (P : FG C) : Nonempty (VelocityData P)

variable [GenericKit.{u}] [VelocityKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q R : FG C}

def velocityData (P : FG C) : VelocityData P := (VelocityKit.ex P).some

/-- Move along a velocity, for one unit of time. -/
def CForm.advance : CForm P → Score2 (Sb P) → CForm P :=
  (velocityData P).advance

namespace LForm

/-- Square integrable flags are directions of the cell of a form. -/
def velocity (L : LForm P) : Score2 (Sb P) ≃ᵢ Tits L.Cell :=
  (velocityData P).velocity L

theorem velocity_ray_val (L : LForm P) (x : L.Cell) (F : Score2 (Sb P)) (t : ℝ) :
    ((velocity L F).ray x t).val = CForm.advance x.val (F.scale t) :=
  (velocityData P).ray_val ..

theorem velocity_displacement_one (L : LForm P) (x : L.Cell) (F : Score2 (Sb P)) :
    displacement x ((velocity L F).ray x 1) = F.law :=
  (velocityData P).displacement_ray_one ..

end LForm

namespace CForm

@[fun_prop] theorem continuous_advance {X : Type*} [TopologicalSpace X]
    {f : X → CForm P} {g : X → Score2 (Sb P)} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ advance (f x) (g x)) :=
  (velocityData P).cont.comp (hf.prodMk hg)

variable {x x' : CForm P} {y : CForm Q} {F G : Score2 (Sb P)} {t : ℝ}

theorem advance_le :
    advance x F ≤ x' ↔ ∀ t : ℝ,
      restrict (F.ge t).incl_monic (eshift x t) ≤ restrict (F.ge t).incl_monic x' :=
  (velocityData P).advance_le ..

theorem le_advance :
    x' ≤ advance x F ↔ ∀ t : ℝ,
      project (F.gt t).proj_epic x' ≤ project (F.gt t).proj_epic (eshift x t) :=
  (velocityData P).le_advance ..

-- Plateau inequalities.

theorem Integral.to_advance {i : Mor Q P} (h : Integral y (eshift x t) i)
    (hi : i.range ≤ F.ge t) : Integral y (advance x F) i := by
  rw [← (F.ge t).lift_incl i hi, ← integral_restrict (hi := (F.ge t).incl_monic)] at h ⊢
  exact h.mono le_rfl (advance_le.mp le_rfl t)

theorem Integral.from_advance {p : Mor P Q} (h : Integral (eshift x t) y p)
    (hp : F.gt t ≤ p.ker) : Integral (advance x F) y p := by
  rw [← (F.gt t).proj_desc p hp, ← integral_project (hp := (F.gt t).proj_epic)] at h ⊢
  exact h.mono (le_advance.mp le_rfl t) le_rfl

theorem restrict_advance {i : Mor Q P} (hi : i.Monic)
    (h : i.range ≤ F.ge t) (x : CForm P) :
    eshift (restrict hi x) t ≤ restrict hi (advance x F) := by
  rw [← restrict_eshift, le_restrict]
  exact (integral_restrict_self ..).to_advance h

theorem project_advance {p : Mor P Q} (hp : p.Epic)
    (h : F.gt t ≤ p.ker) (x : CForm P) :
    project hp (advance x F) ≤ eshift (project hp x) t := by
  rw [← project_eshift, project_le]
  exact (integral_project_self ..).from_advance h

theorem integral_from_advance (f : Mor P Q) :
    Integral (advance x F) y f ↔ ∀ t,
      Integral (restrict (F.ge t).incl_monic (eshift x t)) y ((F.ge t).incl ≫ₐ f) := by
  refine (and_iff_right (show advance x F ≤ _ from le_rfl)).symm.trans ?_
  rw [← le_pull, advance_le]
  simp_rw [le_restrict, integral_to_pull, ← le_restrict (hi := (F.ge _).incl_monic)]
  exact forall_congr' fun t ↦ and_iff_right (advance_le.mp le_rfl t)

theorem integral_to_advance (f : Mor Q P) :
    Integral y (advance x F) f ↔ ∀ t,
      Integral y (project (F.gt t).proj_epic (eshift x t)) (f ≫ₐ (F.gt t).proj) := by
  refine (and_iff_left (show advance x F ≤ _ from le_rfl)).symm.trans ?_
  rw [← push_le, le_advance]
  simp_rw [project_le, integral_from_push, ← project_le (hp := (F.gt _).proj_epic)]
  exact forall_congr' fun t ↦ and_iff_left (le_advance.mp le_rfl t)

theorem Integral.advance {f : Mor P Q} (h : Integral x y f) {H : Score2 (Sb Q)}
    (hcut : ∀ t a, a ∈ F.ge t → f a ∈ H.ge t) :
    Integral (CForm.advance x F) (CForm.advance y H) f := by
  rw [integral_from_advance]
  intro t
  refine ((integral_restrict_self ..).seq ((integral_eshift t).mpr h)).to_advance ?_
  exact Mor.range_le_iff.mpr fun _ ↦ by rw [Mor.seq_apply]; exact hcut _ _ (Sb.incl_mem ..)

theorem mono_advance (h : x ≤ x') (k : F ≤ G) :
    advance x F ≤ advance x' G := by
  rw [← integral_aid] at h ⊢
  exact h.advance fun t _ ha ↦ by rw [Mor.aid_apply]; exact k t ha

theorem advance_constant (x : CForm P) (t : ℝ) :
    advance x (.constant t) = eshift x t := by
  apply le_antisymm
  · rw [← integral_aid]
    exact ((integral_aid ..).mpr le_rfl).from_advance (by simp)
  · rw [← integral_aid]
    exact ((integral_aid ..).mpr le_rfl).to_advance (by simp)

@[simp] theorem advance_zero (x : CForm P) : advance x 0 = x := by
  change advance x (.constant 0) = _
  rw [advance_constant, eshift_zero]

theorem advance_eshift (x : CForm P) (t : ℝ) (F : Score2 (Sb P)) :
    advance (eshift x t) F = eshift (advance x F) t := by
  apply le_antisymm
  · rw [advance_le]
    intro s
    rw [eshift_add, add_comm, ← eshift_add, restrict_eshift, restrict_eshift _ _ t, eshift_le_eshift]
    exact advance_le.mp le_rfl s
  · rw [le_advance]
    intro s
    rw [eshift_add, add_comm, ← eshift_add, project_eshift, project_eshift, eshift_le_eshift]
    exact le_advance.mp le_rfl s

theorem advance_addConst (x : CForm P) (F : Score2 (Sb P)) (t : ℝ) :
    advance x (F.addConst t) = eshift (advance x F) t := by
  rw [← advance_eshift]
  refine eq_of_forall_ge_iff fun y ↦ ?_
  rw [advance_le, advance_le]
  constructor
  · intro h s
    specialize h (t+s)
    rw [Score2.toScore_addConst, Score.ge_addConst, add_sub_cancel_left] at h
    rw [eshift_add]
    exact h
  · intro h s
    rw [Score2.toScore_addConst, Score.ge_addConst]
    specialize h (s-t)
    rwa [eshift_add, add_sub_cancel] at h

end CForm

namespace LForm

theorem velocity_ray_one_val (L : LForm P) (x : L.Cell) (F : Score2 (Sb P)) :
    ((velocity L F).ray x 1).val = CForm.advance x.val F := by
  rw [velocity_ray_val, show F.scale 1 = F from Score2.toScore_injective F.toScore.scale_one]

@[simp] theorem velocity_zero (L : LForm P) : L.velocity 0 = 0 := by
  ext x t
  rw [velocity_ray_val, show (0 : Score2 (Sb P)).scale t = 0 by
    apply Score2.toScore_injective
    simp, CForm.advance_zero, Tits.zero_ray]

end LForm
end OAI.NumberTheory.Langlands
