module

public import OAI.NumberTheory.Langlands.DegreesPair
public import OAI.Geometry.Langlands.Rescaled.CAT0Rescaled
import OAI.NumberTheory.Langlands.Concave.Moreau
import Mathlib.Basic.Real.Pointwise

/-!
# Change units in degrees
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Geometry.Langlands

variable {X : Type*} [MetricSpace X] [CAT0 X]

namespace Concave

variable (f : Concave X) (c : PosReal)

/-- Change distance units by `c`, degree units by `c²`. -/
def rescale : Concave (Rescaled c X) where
  dom := Rescaled.val ⁻¹' f.dom
  val x := (c : ℝ)^2 * f x.val
  nonempty := f.nonempty.preimage Rescaled.equiv.surjective
  concave := by
    let g := f.scale ((c : ℝ)^2) (pow_pos c.property _)
    constructor
    · intro x hx y hy t h h'
      rw [Set.mem_preimage, Rescaled.val_interp]
      exact f.concave.1 hx hy h h'
    intro x hx y hy t h h'
    simp only [Rescaled.val_interp]
    exact g.concave.2 hx hy h h'
  isClosed a := ((f.scale _ (pow_pos c.property 2)).isClosed a).preimage
    Rescaled.uniformContinuous_val.continuous

@[simp] theorem mem_rescale_dom (x) : x ∈ (f.rescale c).dom ↔ x.val ∈ f.dom := Iff.rfl
@[simp] theorem rescale_apply (x) : f.rescale c x = (c : ℝ)^2 * f x.val := rfl

@[simp] theorem M_rescale (t) (x) : (f.rescale c).M t x = (c : ℝ)^2 * f.M t x.val := by
  unfold M
  refine (congrArg sSup ?_).trans (Real.sSup_smul_of_nonneg (sq_nonneg (c : ℝ)) _)
  ext a
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨_, ⟨y.val, hy, rfl⟩, ?_⟩
    simp only [smul_eq_mul, rescale_apply, Rescaled.dist_eq]
    ring
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨⟨y⟩, hy, ?_⟩
    simp only [smul_eq_mul, rescale_apply, Rescaled.dist_eq]
    ring

theorem prox_rescale [CompleteSpace X] {t} (ht : 0 < t) (x) :
    (f.rescale c).prox t x = ⟨f.prox t x.val⟩ := by
  apply prox_eq _ ht _ (by rw [mem_rescale_dom]; exact f.prox_mem ht _)
  rw [M_rescale, rescale_apply, Rescaled.dist_eq, f.M_eq ht]
  exact le_of_eq (by ring)

@[simp] theorem slopeLe_rescale (x) (s) :
    (f.rescale c).SlopeLe x (c * s) ↔ f.SlopeLe x.val s := by
  have h (y) :
      f.rescale c y - f.rescale c x ≤ c * s * dist x y ↔
      f y.val - f x.val ≤ s * dist x.val y.val := by
    rw [rescale_apply, rescale_apply, Rescaled.dist_eq,
      show (_ : ℝ) * s * (c * dist x.val y.val) =
        (c : ℝ)^2 * (s * dist x.val y.val) from by ring,
      ← mul_sub, mul_le_mul_iff_right₀ (pow_pos c.property 2)]
  exact ⟨fun a => ⟨a.mem, nonneg_of_mul_nonneg_right a.nonneg c.property,
      fun y hy => (h ⟨y⟩).mp (a.le hy)⟩,
    fun a => ⟨a.mem, mul_nonneg c.property.le a.nonneg,
      fun y hy => (h y).mpr (a.le hy)⟩⟩

end Concave

namespace DegreePair

variable (D : DegreePair X) (c : PosReal)

def rescale : DegreePair (Rescaled c X) where
  h := D.h.rescale c
  v := D.v.rescale c
  nonempty := D.nonempty.preimage Rescaled.equiv.surjective

@[simp] theorem mem_rescale_dom (x) : x ∈ (D.rescale c).dom ↔ x.val ∈ D.dom := Iff.rfl
@[simp] theorem h_rescale : (D.rescale c).h = D.h.rescale c := rfl
@[simp] theorem v_rescale : (D.rescale c).v = D.v.rescale c := rfl

omit [CAT0 X] in
private theorem ext {f g : Concave X} (hd : f.dom = g.dom) (hv : ∀ x, f x = g x) : f = g := by
  cases f; cases g; exact Concave.mk.injEq .. |>.mpr ⟨hd, funext hv⟩

@[simp] theorem mix_rescale (a b) :
    (D.rescale c).mix a b = (D.mix a b).rescale c := by
  refine ext rfl (fun x => ?_)
  change pos a * ((c : ℝ)^2 * D.h x.val) + pos b * ((c : ℝ)^2 * D.v x.val) =
    (c : ℝ)^2 * (pos a * D.h x.val + pos b * D.v x.val)
  ring

@[simp] theorem surplus_rescale (a b x) :
    (D.rescale c).surplus a b x = (c : ℝ)^2 * D.surplus a b x.val := by
  simp only [surplus, mix_rescale, h_rescale, v_rescale, Concave.M_rescale]
  ring

theorem HasReserve.rescale {D} {r} (h : HasReserve (X := X) D r) :
    (D.rescale c).HasReserve ((c : ℝ)^2 * r) := by
  intro a b ha hb x
  rw [surplus_rescale, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h ha hb _) (sq_nonneg _)

theorem HasError.rescale {D} {r} (h : HasError (X := X) D r) :
    (D.rescale c).HasError ((c : ℝ)^2 * r) := by
  intro a b ha hb x
  rw [surplus_rescale, mul_assoc, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (h ha hb _) (sq_nonneg _)

end DegreePair
end OAI.NumberTheory.Langlands
