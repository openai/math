module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Marks
import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites CategoryTheory

variable {k : Type} [CommRing k]

theorem Sites.regular_coeff_flat {S T : Aff k} {f : S ⟶ T} (h : IsFlatMap f)
    {r : T.unop} (hr : IsRegular r) : IsRegular (coeff f r) := by
  let := (coeff f).toRingHom.toAlgebra
  have : Module.Flat T.unop S.unop := h
  have hinj : IsLeftRegular (coeff f r) :=
    Module.Flat.isSMulRegular_of_isRegular (M := S.unop) hr
  exact (Commute.isRegular_iff (fun _ => mul_comm _ _)).mpr hinj

theorem Marks.Regular.flat {X : Type} [TopologicalSpace X] {D : Display k}
    {M : Marks X D} {S T : D.Test} (h : M.Regular T) (f : S ⟶ T) (hf : IsFlatMap (baseMap f)) :
    M.Regular S := by
  intro b
  obtain ⟨d, hd, hr⟩ := h b
  refine ⟨_, ?_, regular_coeff_flat hf hr⟩
  rw [← (M.ord b).map f]
  exact Ideal.mem_map_of_mem _ hd

end OAI.NumberTheory.Langlands.FundamentalCurve
