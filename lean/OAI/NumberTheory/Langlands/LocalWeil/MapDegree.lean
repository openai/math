module

public import OAI.NumberTheory.Langlands.LocalWeil.LocalMap
public import OAI.NumberTheory.Langlands.LocalWeil.Degree
public import OAI.NumberTheory.Langlands.RingHom.Explicit

import OAI.NumberTheory.Langlands.ClosureHom.Correspondence

/-! Index and Weil-degree compatibility. -/

public section

namespace OAI.NumberTheory.Langlands.LocalWeil

open Langlands

variable {K L : Type}
    [NontriviallyNormedField K] [LocalFld K] [NontriviallyNormedField L] [LocalFld L]
    (f : ClosureHom K L) (hf : Continuous f.base)

theorem index_map :
    (map f hf).toMonoidHom.range.index = f.base.degree := by
  rw [index_map_eq]
  exact f.index_range (f.base.finite_of_continuous_local hf)

variable [IsUltrametricDist K] [IsUltrametricDist L]

theorem deg_map (w) :
    WeilDegree.deg (map f hf w) = resDegree K L * WeilDegree.deg w := by
  rw [deg_eq, degree_map, toAdd_pow, nsmul_eq_mul, deg_eq]

theorem compatible_map : WeilDegree.Compatible (map f hf).toMonoidHom :=
  ⟨(map f hf).continuous, resDegree K L, f.base.local_resCard_eq hf, deg_map f hf⟩

theorem compatible_map_d : (compatible_map f hf).d = resDegree K L := by
  obtain ⟨w, hw⟩ := (WeilDegree.deg_surjective (W := LocalWeil L)) 1
  have h := (compatible_map f hf).deg_eq w
  change WeilDegree.deg (map f hf w) = _ at h
  rw [deg_map, hw, mul_one, mul_one] at h
  exact_mod_cast h.symm

end OAI.NumberTheory.Langlands.LocalWeil
