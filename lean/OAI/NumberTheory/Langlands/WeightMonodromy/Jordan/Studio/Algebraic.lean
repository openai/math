module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio.Release
public import OAI.NumberTheory.Langlands.WDSize
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Algebraicity and the edge via monitored annihilators
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio

set_option autoImplicit false


open Module Polynomial

variable {L L' M M' : Type} [Field L] [Field L'] [CharZero L] [CharZero L']
  [AddCommGroup M] [Module L M] [FiniteDimensional L M]
  [AddCommGroup M'] [Module L' M'] [FiniteDimensional L' M']
  {A : End L M} {B : End L' M'} {r : ℝ} {full : Prop}
  {E : Type} [Field E] [NumberField E] {j : E →+* L} {j' : E →+* L'}


omit [NumberField E] [CharZero L] in
private theorem root {p : E[X]} (d : minpoly L A ∣ p.map j)
    {x} (hx : x ∈ A.charpoly.roots) : (p.map j).IsRoot x := by
  have : (minpoly L A).IsRoot x := by
    rw [← End.hasEigenvalue_iff_isRoot, End.hasEigenvalue_iff_isRoot_charpoly]
    exact isRoot_of_mem_roots hx
  exact dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr this).trans d)

private theorem alg {p : E[X]} (nz : p ≠ 0) (d : minpoly L A ∣ p.map j)
    (x) (hx : x ∈ A.charpoly.roots) : IsAlgebraic ℚ x := by
  let := j.toAlgebra
  rw [Algebra.IsAlgebraic.isAlgebraic_iff ℚ E]
  refine ⟨p,nz,?_⟩
  rw [← eval_map_algebraMap]
  exact root d hx

theorem Release.algebraic (h : Release j j' A B r full) :
    (∀ x ∈ A.charpoly.roots, IsAlgebraic ℚ x) ∧
    (∀ x ∈ B.charpoly.roots, IsAlgebraic ℚ x) := by
  obtain ⟨p,nz,d,d',-⟩ := h.ann
  exact ⟨alg nz d, alg nz d'⟩

def Sharp (r : ℝ) (A : End L M) (x : L) : Prop :=
  IsIntegral ℤ x ∧ AllNormLe x r ∧
    (HasAllNorm x r → (minpoly L A).rootMultiplicity x ≤ 1)

omit [CharZero L'] [FiniteDimensional L' M'] in
theorem Release.sharp (h : Release j j' A B r full) (hf : full)
    (x : E) (hx : j x ∈ A.charpoly.roots) : Sharp r A (j x) := by
  obtain ⟨p,nz,d,-,edge⟩ := h.ann
  have hr : p.IsRoot x := by simpa [IsRoot,eval_map_apply] using root d hx
  obtain ⟨hi,hb,hs⟩ := edge hf x hr
  refine ⟨IsIntegral.map_of_comp_eq (.id ℤ) j (Subsingleton.elim ..) hi,
    (allNormLe_iff.mpr hb).map j, fun he ↦ ?_⟩
  have lim := hs (hasAllNorm_iff.mp ((hasAllNorm_map_iff ..).mp he))
  have qn : p.map j ≠ 0 := by simpa
  obtain ⟨g,hg⟩ := d
  rw [eq_rootMultiplicity_map j.injective, hg, rootMultiplicity_mul (hg ▸ qn)] at lim
  exact (Nat.le_add_right ..).trans lim

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio
