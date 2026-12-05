module

public import Mathlib.Analysis.Normed.Operator.NormedSpace

namespace OAI

/-!
# The fixed part of a real Banach-space involution

We use this construction for both configuration and equation spaces in
isolating the stratum whose charged spinor part vanishes.
-/

public section

namespace Yamabe.Continuation.PerturbedEquations

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (u : X →L[ℝ] X)

/-- Fixed subspace. -/
@[expose] def Fixed : Submodule ℝ X where
  carrier := {x | u x = x}
  zero_mem' := u.map_zero
  add_mem' := fun {x y} hx hy =>
    (u.map_add x y).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' := fun c x hx =>
    (u.map_smul c x).trans (congrArg (c • ·) hx)

theorem mem_Fixed {x : X} : x ∈ Fixed u ↔ u x = x := Iff.rfl

theorem fixed_coe (x : Fixed u) : u (x : X) = x := x.2

instance : IsClosed (Fixed u : Set X) := isClosed_eq u.continuous continuous_id

instance [CompleteSpace X] : CompleteSpace (Fixed u) :=
  IsClosed.completeSpace_coe (s := (Fixed u : Set X))

open Classical in
/-- Averaging projector for an involution. We totalize by zero. -/
noncomputable def proj : X →L[ℝ] Fixed u :=
  if h : Function.Involutive u then
    ((2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ X + u)).codRestrict (Fixed u) (fun x => by
      show u ((2⁻¹ : ℝ) • (x + u x)) = _
      rw [map_smul, map_add, h, add_comm]; rfl)
  else 0

variable {u}

theorem coe_proj (h : Function.Involutive u) (x : X) :
    ((proj u x) : X) = (2⁻¹ : ℝ) • (x + u x) := by
  unfold proj
  rw [dite_eq_left h]; rfl

theorem coe_proj_of_fix (h : Function.Involutive u) {x : X} (hx : u x = x) :
    ((proj u x) : X) = x := by
  rw [coe_proj h, hx, ← two_smul ℝ, inv_smul_smul₀ (by simp : (2 : ℝ) ≠ 0)]

theorem proj_coe (h : Function.Involutive u) (x : Fixed u) : proj u x = x :=
  Subtype.ext (coe_proj_of_fix h x.2)

theorem proj_comp_subtype (h : Function.Involutive u) :
    proj u ∘L (Fixed u).subtypeL = ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext (proj_coe h)

theorem proj_u (h : Function.Involutive u) (x : X) : proj u (u x) = proj u x := by
  apply Subtype.ext
  rw [coe_proj h, coe_proj h, h, add_comm]

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {v : Y →L[ℝ] Y}

theorem proj_natural (hu : Function.Involutive u) (hv : Function.Involutive v)
    (L : X →L[ℝ] Y) (h : ∀ x, L (u x) = v (L x)) (x : X) :
    L (proj u x) = proj v (L x) := by
  rw [coe_proj hu, coe_proj hv, map_smul, map_add, h]

end Yamabe.Continuation.PerturbedEquations

end

end OAI
