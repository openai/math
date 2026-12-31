module

public import OAI.NumberTheory.Langlands.Blocks.ArchIndLower
public import OAI.NumberTheory.Langlands.HeckeDefs
public import OAI.NumberTheory.Langlands.HilbRepCore
public import OAI.NumberTheory.Langlands.HilbRepOps

/-!
# Principal series (definition)

Normalized induction for any list of quasicharacters.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}

namespace Blocks

variable {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι) (χ : ι → LocalChar K)

/-- Character on Levi via determinants. -/
def leviChar : (∀ i, MGL (s.size i) K) →ₜ* ℂˣ where
  toFun g := ∏ i, χ i (MGL.det (g i))
  map_one' := by simp
  map_mul' _ _ := by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
  continuous_toFun := continuous_finsetProd _ (fun i _ =>
    (χ i).continuous.comp (Matrix.GeneralLinearGroup.continuous_det.comp (continuous_apply i)))

lemma leviChar_apply (g : ∀ i, MGL (s.size i) K) :
    s.leviChar χ g = ∏ i, χ i (MGL.det (g i)) := rfl

/-- One-dimensional representation of the Levi on `ℂ`. -/
abbrev leviLine : HilbRep (∀ i, MGL (s.size i) K) :=
  (HilbRep.trivial _).twist (s.leviChar χ)

lemma leviLine_ρ (g) (z : ℂ) :
    (s.leviLine χ).ρ g z = (s.leviChar χ g : ℂ) * z := rfl

end Blocks

/-- Archimedean principal series for any tuple of local characters. -/
abbrev Arch.principal [LocalFld K] (χ : Fin n → LocalChar K) : HilbRep (MGL n K) :=
  (Blocks.ones n).lowerInd ((Blocks.ones n).leviLine χ)

end OAI.NumberTheory.Langlands
