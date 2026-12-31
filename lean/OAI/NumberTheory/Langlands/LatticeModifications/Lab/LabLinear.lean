module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabWide
public import OAI.NumberTheory.Langlands.Euler.Core
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Real and rational linear routes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open Euler

variable {ι κ ν : Type}

/-- Complexification of a linear map on real labels. -/
def cx (f : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) : (ι → ℂ) →ₗ[ℂ] (κ → ℂ) where
  toFun z := rc (f (re z)) + ic (f (im z))
  map_add' z w := by simp only [map_add]; exact add_add_add_comm ..
  map_smul' c z := by
    change _ = c • _
    let p := rc (f (re (c • z))) + ic (f (im (c • z)))
    let q := c • (rc (f (re z)) + ic (f (im z)))
    have hr : re p = re q := by simp [p, q, re_smul, -smul_add]
    have hi : im p = im q := by simp [p, q, im_smul, -smul_add]
    change p = q
    rw [← rc_add_ic p, hr, hi, rc_add_ic]

/-- Real extension of a linear map on rational labels. -/
def rx [Finite ι] (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) :=
  columns fun i => qr (f (axis i))

@[simp] theorem cx_rc (f : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (x) :
    cx f (rc x) = rc (f x) := by simp [cx]

@[simp] theorem qr_axis (i : ι) : qr (axis i) = axis i := by
  classical
  ext j
  by_cases h : j = i <;> simp [axis_eq_single, h]

@[simp] theorem rc_axis (i : ι) : rc (axis i) = axis i := by
  classical
  ext j
  by_cases h : j = i <;> simp [axis_eq_single, h]

@[simp] theorem rx_axis [Finite ι] (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) (i) :
    rx f (axis i) = qr (f (axis i)) := columns_axis ..

@[simp] theorem rx_qr [Finite ι] (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) (x) :
    rx f (qr x) = qr (f x) := by
  let := Fintype.ofFinite ι
  rw [← sum_smul_axis x]
  simp only [map_sum, map_smul, qr_axis, (rx f).map_smul_of_tower, rx_axis]

namespace Route

def ofReal (f : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) : Route ι κ where
  run := cx f
  lin := cx f
  vec := f
  move' := map_add _
  real := cx_rc _

def ofRat [Finite ι] (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) : Route ι κ :=
  ofReal (rx f)

@[simp] theorem ofReal_apply (f : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (z) :
    ofReal f z = cx f z := rfl

@[simp] theorem ofReal_lin (f : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) :
    (ofReal f).lin = cx f := rfl

@[simp] theorem ofReal_vec (f : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) :
    (ofReal f).vec = f := rfl

theorem ofReal_id : ofReal LinearMap.id = id ι :=
  ext_vec (map_zero _) (fun _ => rfl)

theorem ofReal_comp (g : (κ → ℝ) →ₗ[ℝ] (ν → ℝ)) (f : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) :
    ofReal (g.comp f) = (ofReal g).comp (ofReal f) :=
  ext_vec (by simp) (fun _ => rfl)

variable [Finite ι]

@[simp] theorem ofRat_apply (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) (z) :
    ofRat f z = cx (rx f) z := rfl

@[simp] theorem ofRat_lin (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) :
    (ofRat f).lin = cx (rx f) := rfl

@[simp] theorem ofRat_vec (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) :
    (ofRat f).vec = rx f := rfl

theorem ext_qr {p q : Route ι κ} (h : p 0 = q 0)
    (v : ∀ x, p.vec (qr x) = q.vec (qr x)) : p = q := by
  apply ext_vec h
  exact congrFun (dense_qr.equalizer p.continuous_vec q.continuous_vec (funext v))

theorem ofRat_id : ofRat LinearMap.id = id ι :=
  ext_qr (by simp) (by simp)

theorem ofRat_comp [Finite κ] (g : (κ → ℚ) →ₗ[ℚ] (ν → ℚ)) (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) :
    ofRat (g.comp f) = (ofRat g).comp (ofRat f) :=
  ext_qr (by simp) (by simp)

theorem safe_ofRat {L : Lab ι} {M : Lab κ} (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ))
    (h : ∀ x, L.Pos (qr x) → M.NN (qr (f x))) :
    (ofRat f).Safe L M := by
  constructor
  · simpa using M.zero_mem_ctube
  · intro x hx
    have c := M.closed_nn.preimage (ofRat f).continuous_vec
    refine closure_minimal ?_ c hx.closure_qpos
    rintro _ ⟨hy, y, rfl⟩
    change M.NN ((ofRat f).vec (qr y))
    simpa using h y hy

theorem enters_ofRat {L : Lab ι} {M : Lab κ} (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ))
    (h : ∀ x, L.Pos (qr x) → M.Pos (qr (f x))) :
    (ofRat f).Enters L M := by
  obtain ⟨x, hx⟩ := L.exists_qpos
  refine (safe_ofRat f (fun y hy => (h y hy).nn)).enters (z := ic (qr x)) ?_
  rw [mem_tube, im_run]
  simpa using h x hx

end Route
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
