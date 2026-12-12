module

public import OAI.NumberTheory.Vojta.Geometry.Slope.TangentTensorCriterion
public import OAI.NumberTheory.Vojta.Geometry.Slope.MultilinearForms
public import OAI.NumberTheory.Vojta.Geometry.Foliation.Algebraicity
public import OAI.NumberTheory.Vojta.Geometry.Slope.TangentSlopeCriterion
import OAI.NumberTheory.Vojta.Geometry.Foliation.SlopeTransfer
import Mathlib.Algebra.CharP.Algebra

/-!
Reduction of the explicit tensor bound to:
* A multilinear slope inequality.
* Local log differential comparison (encapsulated here as the reduction to
  the first-integrals statement).
-/

namespace OAI.NumberTheory.Vojta.Geometry

public theorem tensorReduction (h : SlopeInequality) (hf : Foliation.Transfer → TangentBound) :
    TensorBound := by
  intro K V k _ _ _ _ _ _ _ G τ hk hτ hj ι _ t ht g hg hunit
  let : CharZero K := charZero_of_injective_ringHom (algebraMap k K).injective
  obtain ⟨m, hm, hmin, hv⟩ := hf (foliationTransfer h) K V k G τ hk hτ hj
  have hu := h.unit m hm (hv.mono fun _ hx ↦ hx.1) 0 hmin ι t (by
    contrapose! ht
    ext d
    exact ht _) g hg
  rw [mul_zero] at hu
  apply hu
  filter_upwards [hv, hunit] with v hv hunit d hd
  exact hunit d (fun i ↦ (hv.2 _ _).mp (hd i))

end OAI.NumberTheory.Vojta.Geometry
