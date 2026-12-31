module

public import OAI.NumberTheory.Langlands.WD.MapBasic
public import OAI.NumberTheory.Langlands.WD.Fss
import OAI.NumberTheory.Langlands.WD.Morphism
import OAI.LinearAlgebra.Langlands.SemisimpleBaseChange

/-!
# Frobenius-semisimplicity and scalar extension
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WD

open LinearAlgebra.Langlands

variable {k l W : Type} [Field k] [Field l] [CharZero k] [CharZero l]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (σ : k →+* l)
  (D : WD k W) (e : D.Equiv D)

theorem fss_map_iff : (D.map σ).Fss ↔ D.Fss :=
  letI := σ.toAlgebra
  isSemisimple_baseChange_iff (l := l) (f := D.r.ρ (WeilDegree.frob W))

variable {D} in
theorem Fss.map (h : D.Fss) : (D.map σ).Fss :=
  (fss_map_iff ..).mpr h

variable {D} in
theorem Equiv.map_zpow_eq (n : ℤ) : (e ^ n).map σ = (e.map σ) ^ n := by
  let f : D.Equiv D →* (D.map σ).Equiv (D.map σ) := {
    toFun := Equiv.map σ
    map_one' := Equiv.ext (fun _ => DFunLike.congr_fun (Hom.map_id σ D) _)
    map_mul' a b := Equiv.ext (fun _ => DFunLike.congr_fun (Hom.map_comp σ a.toHom b.toHom) _)
  }
  exact map_zpow f e n

theorem map_untwist : (D.untwist e).map σ = (D.map σ).untwist (e.map σ) := by
  let := σ.toAlgebra
  refine ext (D.map σ) (fun g x => ?_) (fun _ => rfl)
  change (D.r.ρ g ∘ₗ (e ^ (-WeilDegree.deg g)).op).baseChange l x =
      (D.r.ρ g).baseChange l (((e.map σ) ^ _).op x)
  rw [← Equiv.map_zpow_eq, LinearMap.baseChange_comp]
  rfl

variable {D e} in
theorem IsFrobUnipotentPart.map (h : D.IsFrobUnipotentPart e) :
    (D.map σ).IsFrobUnipotentPart (e.map σ) := by
  refine ⟨?_, by rw [← map_untwist]; exact h.2.map σ⟩
  let := σ.toAlgebra
  have h' := h.1.map (Module.End.baseChangeHom k l D)
  rw [map_sub, map_one] at h'
  exact h'

end OAI.NumberTheory.Langlands.WD
