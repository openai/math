module

public import OAI.Yamabe.Manifolds.Bundle.TransitionFunctions
public import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothHom
import OAI.Yamabe.Manifolds.Bundle.Basic

namespace OAI

set_option autoImplicit false

public section

namespace Yamabe.Manifolds.Bundle

open Set

variable {X G : Type} [TopologicalSpace X] [Space X]
variable [Group G] [TopologicalSpace G] [Space G] [SmoothGroup G]
variable {s t : Set X} {u : X → G} {k : ℕ∞}
variable (hs : IsOpen s) (ht : IsOpen t) (hc : s ∪ t = univ) (hu : SmoothOn k u (s ∩ t))
include hs ht hc hu

omit [SmoothGroup G] hs ht hc hu in
theorem clutch_left : (clutch s u).SmoothFrameOn k (fun _ => 1) s := by
  intro x hx
  simp only [SmoothFrameWithin, clutch, ite_eq_left hx, mul_one]
  exact smoothWithin_const

omit hc in
theorem clutch_right : (clutch s u).SmoothFrameOn k (fun x => (u x)⁻¹) t := by
  intro x hx
  by_cases hx' : x ∈ s
  · simp only [SmoothFrameWithin, clutch, ite_eq_left hx', inv_one, one_mul]
    exact (hu.ginv.smoothAt ((hs.inter ht).mem_nhds ⟨hx', hx⟩)).smoothWithin
  · simp only [SmoothFrameWithin, clutch, ite_eq_right hx', mul_inv_rev, inv_inv, mul_assoc,
      mul_inv_cancel, mul_one]
    exact smoothWithin_const

theorem clutch_regular : (clutch s u).Regular k := by
  have norm (x) : (clutch s u).frame x x = 1 := by
    simp only [clutch, inv_mul_cancel, ite_self]
  intro x
  rcases (show x ∈ s ∪ t from hc.symm ▸ mem_univ _) with hx | hx
  · exact (RegularOn.of_smoothFrameOn clutch_left (fun y _ => norm y)).regularAt
      (hs.mem_nhds hx)
  · exact (RegularOn.of_smoothFrameOn (clutch_right hs ht hu) (fun y _ => norm y)).regularAt
      (ht.mem_nhds hx)

end Yamabe.Manifolds.Bundle

end
end OAI
