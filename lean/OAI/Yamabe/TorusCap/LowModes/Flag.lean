module

public import OAI.Yamabe.TorusCap.LowModes.Spaces

namespace OAI

/-!
# Flag rows

At a possibly singular chamber point, soft constraints are
* `x` zero,
* vanishing of `zLow` on `z`,
* vanishing of `wLow` on `w`.

Times without resonance have correspondingly empty index sets. The
lift maps are right inverses by extension by zero on complementary
coordinates. Their composites with the rows, in reverse order, are
the projections `rejZ` and `rejW` onto the discarded subspaces.
-/

public noncomputable section

namespace Yamabe.TorusCap.LowModes
open Yamabe.Monopole Chambers

abbrev LowTransverse (t : TorusAngles) := ↥t.roots → ℂ
abbrev LowSpinor (c : Chamber) (t : TorusAngles) := ↥(t.res \ c.plus t) → ℂ

def zLow (t : TorusAngles) : ComplexAdjoint →L[ℝ] LowTransverse t :=
  ContinuousLinearMap.pi fun i => (ComplexAdjoint.root (lowerAxis t i)).restrictScalars ℝ

theorem zLow_apply (t : TorusAngles) (z : ComplexAdjoint) (i : ↥t.roots) :
    zLow t z i = ComplexAdjoint.root (lowerAxis t i) z := by rfl

def wLow (c : Chamber) (t : TorusAngles) : Spinor →L[ℝ] LowSpinor c t :=
  ContinuousLinearMap.pi fun i => (Spinor.proj i).restrictScalars ℝ

theorem wLow_apply (c : Chamber) (t : TorusAngles) (w : Spinor) (i : ↥(t.res \ c.plus t)) :
    wLow c t w i = w i := by rw [← Spinor.proj_apply]; rfl

private def zRow (t : TorusAngles) : Axis → LowTransverse t →L[ℝ] ℂ :=
  Function.extend (fun i : ↥t.roots => lowerAxis t i) ContinuousLinearMap.proj 0

private theorem zRow_lower (t : TorusAngles) (i : ↥t.roots) :
    zRow t (lowerAxis t i) = ContinuousLinearMap.proj i := by
  exact ((lowerAxis_injective t).comp Subtype.val_injective).extend_apply _ _ _

private theorem zRow_zero {t : TorusAngles} {a : Axis} (ha : a ∉ lows t) : zRow t a = 0 :=
  Function.extend_apply' _ (fun _ => 0) _ (fun ⟨i,h⟩ => ha (mem_lows.mpr ⟨i,i.2,h⟩))

private def transverseLiftFull (t : TorusAngles) : LowTransverse t →ₗ[ℝ] ComplexAdjoint where
  toFun v := ComplexAdjoint.ofFun fun a => zRow t a v
  map_add' v v' := by
    apply ComplexAdjoint.ext; intro a
    simp only [ComplexAdjoint.root_ofFun, map_add]
  map_smul' r v := by
    apply ComplexAdjoint.ext; intro a
    simp only [ComplexAdjoint.root_real_smul, ComplexAdjoint.root_ofFun, map_smul, RingHom.id_apply]

def transverseLift (t : TorusAngles) : LowTransverse t →L[ℝ] transverseSpace t :=
  (transverseLiftFull t).toContinuousLinearMap.codRestrict _ fun v => mem_transverseSpace.mpr fun a ha => by
    change ComplexAdjoint.root a (ComplexAdjoint.ofFun _) = 0
    rw [ComplexAdjoint.root_ofFun, zRow_zero (fun h => ha (lows_subset_axes t h))]
    rfl

theorem root_transverseLift (t : TorusAngles) (v : LowTransverse t) (i : ↥t.roots) :
    ComplexAdjoint.root (lowerAxis t i) (transverseLift t v) = v i := by
  change ComplexAdjoint.root _ (ComplexAdjoint.ofFun _) = _
  rw [ComplexAdjoint.root_ofFun, zRow_lower]
  rfl

theorem root_transverseLift_zero {t : TorusAngles} (v : LowTransverse t) {a : Axis}
    (ha : a ∉ lows t) :
    ComplexAdjoint.root a (transverseLift t v) = 0 := by
  change ComplexAdjoint.root _ (ComplexAdjoint.ofFun _) = _
  rw [ComplexAdjoint.root_ofFun, zRow_zero ha]
  rfl

@[simp] theorem zLow_transverseLift (t : TorusAngles) (v : LowTransverse t) : zLow t (transverseLift t v) = v := by
  funext i; rw [zLow_apply, root_transverseLift]

def rejZ (t : TorusAngles) : transverseSpace t →L[ℝ] transverseSpace t :=
  transverseLift t ∘L zLow t ∘L (transverseSpace t).subtypeL

theorem rejZ_apply (t : TorusAngles) (z : transverseSpace t) : rejZ t z = transverseLift t
    (zLow t z) := by rfl

theorem root_rejZ (t : TorusAngles) (z : transverseSpace t) (a : Axis) :
    ComplexAdjoint.root a (rejZ t z) = if a ∈ lows t then ComplexAdjoint.root a z else 0 := by
  rw [rejZ_apply]
  split
  next ha =>
    obtain ⟨i,hi,rfl⟩ := mem_lows.mp ha
    rw [root_transverseLift t _ ⟨i,hi⟩, zLow_apply]
  next ha => exact root_transverseLift_zero _ ha

private def spinorLiftFull (c : Chamber) (t : TorusAngles) : LowSpinor c t →ₗ[ℝ] Spinor where
  toFun v := Spinor.mk fun j => if hj : j ∈ t.res \ c.plus t then v ⟨j,hj⟩ else 0
  map_add' v v' := by
    apply Spinor.ext; intro j
    by_cases hj : j ∈ t.res \ c.plus t <;> simp only [Spinor.mk_apply, Spinor.add_apply,
      hj, ↓reduceDIte, Pi.add_apply, add_zero]
  map_smul' r v := by
    apply Spinor.ext; intro j
    simp only [Spinor.mk_apply, Spinor.smul_real_apply, RingHom.id_apply]
    split
    · simp [Complex.real_smul]
    · rw [mul_zero]

def spinorLift (c : Chamber) (t : TorusAngles) : LowSpinor c t →L[ℝ] spinorSpace t :=
  (spinorLiftFull c t).toContinuousLinearMap.codRestrict _ fun v => mem_spinorSpace.mpr fun j hj => by
    change Spinor.mk _ j = 0
    rw [Spinor.mk_apply, dite_eq_right]
    exact fun hj' => hj (Finset.mem_sdiff.mp hj').1

theorem spinorLift_apply (c : Chamber) (t : TorusAngles) (v : LowSpinor c t) (j : Weight) :
    (spinorLift c t v : Spinor) j = if hj : j ∈ t.res \ c.plus t then v ⟨j,hj⟩ else 0 :=
  Spinor.mk_apply _ _

@[simp] theorem wLow_spinorLift (c : Chamber) (t : TorusAngles) (v : LowSpinor c t) :
    wLow c t (spinorLift c t v) = v := by
  funext i; rw [wLow_apply, spinorLift_apply, dite_eq_left i.2]

def rejW (c : Chamber) (t : TorusAngles) : spinorSpace t →L[ℝ] spinorSpace t :=
  spinorLift c t ∘L wLow c t ∘L (spinorSpace t).subtypeL

theorem rejW_apply (c : Chamber) (t : TorusAngles) (w : spinorSpace t) :
    rejW c t w = spinorLift c t (wLow c t w) := by rfl

theorem coeff_rejW (c : Chamber) (t : TorusAngles) (w : spinorSpace t) (j : Weight) :
    (rejW c t w : Spinor) j = if j ∈ t.res \ c.plus t then (w : Spinor) j else 0 := by
  simp only [rejW_apply, spinorLift_apply, wLow_apply, dite_eq_ite]

theorem subsingleton_LowSpinor (c : Chamber) {t : TorusAngles} (h : t.res = ∅) :
    Subsingleton (LowSpinor c t) := by
  unfold LowSpinor
  rw [h, Finset.empty_sdiff]
  infer_instance

end Yamabe.TorusCap.LowModes

end

end OAI
