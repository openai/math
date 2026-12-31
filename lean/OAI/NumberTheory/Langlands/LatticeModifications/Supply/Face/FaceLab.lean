module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stencil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-!
# Width label cones

To each finite supply face associate its positive orthant lab.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face

open Lab

abbrev cone (F : Face) := orthant F

variable (F G : Face)

/-- Width label route, extending by zero and restricting. -/
def route : Route F G :=
  Route.ofRat (F.extendTo G)

@[simp] theorem route_self : F.route F = Route.id F := by
  rw [route, extendTo_self, Route.ofRat_id]

theorem route_comp (H : Face) (h : F ⊆ G) :
    (G.route H).comp (F.route G) = F.route H := by
  rw [route, route, route, ← Route.ofRat_comp, extendTo_comp H h]

theorem extendTo_qr (x : F → ℚ) :
    F.extendTo G (qr x) = qr (F.extendTo G x) := by
  funext c
  simp only [extendTo_apply, extend_apply, qr_apply]
  split
  · rfl
  · rw [Rat.cast_zero]

theorem extendTo_rc (x : F → ℝ) :
    F.extendTo G (rc x) = rc (F.extendTo G x) := by
  funext c
  simp only [extendTo_apply, extend_apply, rc_apply]
  split
  · rfl
  · rw [Complex.ofReal_zero]

theorem rx_extendTo : rx (F.extendTo G) = F.extendTo G :=
  Euler.linearMap_ext fun _ => by rw [← qr_axis, rx_qr, extendTo_qr]

theorem cx_extendTo : cx (F.extendTo G) = F.extendTo G :=
  Euler.linearMap_ext fun _ => by rw [← rc_axis, cx_rc, extendTo_rc]

theorem route_apply (z) : F.route G z = F.extendTo G z := by
  rw [route, Route.ofRat_apply, rx_extendTo, cx_extendTo]

@[simp] theorem route_zero : F.route G 0 = 0 := by rw [route_apply, map_zero]

theorem route_vec : (F.route G).vec = F.extendTo G :=
  F.rx_extendTo G

theorem route_lin : (F.route G).lin = F.extendTo G := by
  rw [route, Route.ofRat_lin, rx_extendTo, cx_extendTo]

theorem safe_route : (F.route G).Safe F.cone G.cone := by
  constructor
  · rw [route_zero]
    exact G.cone.zero_mem_ctube
  · intro x hx
    rw [route_vec]
    exact orthant_nn.mpr (show 0 ≤ F.extendTo G x from extendTo_nonneg (orthant_nn.mp hx))

variable {F} in
/-- A width vector in an earlier face is a label for the larger one. -/
theorem supports.route_pack {x : Col → ℂ} (hx : F.supports x) :
    F.route G (F.pack x) = G.pack x := by
  rw [route_apply, hx.extendTo_pack]

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face
