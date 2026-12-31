module

public import OAI.NumberTheory.Langlands.LocalWD.Comparison.Frame.Specialize
public import OAI.NumberTheory.Langlands.LocalWD.Away.Specialization

/-!
# Away analogue of period frame bridge

Supplement to P7 Group Models dictionary.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD.Away

open LieTheory.Langlands

open Comparison
open scoped TensorProduct Kronecker

variable {k W G : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W] [Group G]
  {c : W → k} {hc : IsParameter c} {i : W →* G}
  {V V' : FRep k G} {D D' : WD k W}
  (F : (comparison hc i).Frame V D)
  (F' : (comparison hc i).Frame V' D')
  (a : k)

theorem atPoint_tensor (x : D) (x' : D') :
    atPoint (F.tensor F') a (x ⊗ₜ[k] x') = atPoint F a x ⊗ₜ[k] atPoint F' a x' := by
  let f := (atPoint F a).toLinearMap
  let g := (atPoint F' a).toLinearMap
  have h : (atPoint (F.tensor F') a).toLinearMap = TensorProduct.map f g := by
    apply mat_injective (R := k) (b := (F.tensor F').c) (c := (F.tensor F').b)
    rw [mat_atPoint]
    change ((F.Y ⊗ₖ F'.Y).map _) =
      mat _ (F.c.tensorProduct F'.c) (F.b.tensorProduct F'.b)
        (TensorProduct.map f g)
    rw [map_kron, mat_tensor, ← mat_atPoint, ← mat_atPoint]
  exact (LinearMap.congr_fun h _).trans (TensorProduct.map_tmul ..)

theorem constant_iff_eq_atPoint (hs : Frame.Smooth (comparison hc i) V) (e : D ≃ₗ[k] V) :
    F.Constant e ↔ e = atPoint F a := by
  have hz : atPoint F a = atPoint F 0 := LinearEquiv.ext fun x => by
    rw [atPoint_from_zero _ a, F.N_zero hs, smul_zero, endExp_zero]
    rfl
  rw [hz]
  have z : F.Constant (atPoint F 0) := mat_atPoint F 0
  exact ⟨fun h => h.unique z, fun h => h.symm ▸ z⟩

end OAI.NumberTheory.Langlands.LocalWD.Away
