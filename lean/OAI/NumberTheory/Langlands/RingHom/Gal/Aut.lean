module

public import OAI.NumberTheory.Langlands.RingHom.Explicit
public import OAI.NumberTheory.Langlands.RingHom.Continuous
import OAI.Analysis.Langlands.NormedFieldIsometries
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Automorphisms of a local field extension are isometries. -/

public section

open OAI.Analysis.Langlands OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.RingHom.Gal
open scoped _root_.RingHom

variable {K L : Type} [NontriviallyNormedField K] [LocalFld K]
  [NontriviallyNormedField L] [LocalFld L] {f : K →+* L}

lemma continuous_local (σ : f.Gal) (hf : Continuous f) : Continuous σ := by
  let := normedAlgebraOfIsometry f (f.isometry_of_continuous_local hf)
  have := LocalFld.finiteDimensional K L
  let g : L ≃ₐ[K] L := σ
  exact g.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional

lemma isometry_local (σ : f.Gal) (hf : Continuous f) : Isometry σ :=
  σ.toRingHom.isometry_of_continuous_local (σ.continuous_local hf)

end OAI.NumberTheory.Langlands.RingHom.Gal
