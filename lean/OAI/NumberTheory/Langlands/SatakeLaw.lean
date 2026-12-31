module

public import OAI.NumberTheory.Langlands.SatakeDefs
public import OAI.NumberTheory.Langlands.Uniformizer
public import OAI.NumberTheory.Langlands.MGL
public import OAI.NumberTheory.Langlands.LocalChar.Unramified

/-!
# The elementary Satake laws for the unitary dual (interface)

These don't involve the smooth classification.
-/

@[expose] public section

open scoped ComplexConjugate

namespace OAI.NumberTheory.Langlands

namespace Satake

open Langlands

/-- A deliberately coarse exponent bounding Satake parameters. -/
def rootBound (n : ℕ) : ℕ := n + n * n + 1

/-- Laws at a spherical representation. -/
structure Laws {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] (π : HilbDual (MGL n K)) : Prop where
  hasSatake : π.rep.HasSatake π.satake
  unramified : LocalChar.Unramified π.central
  prod_eq : π.satake.prod = (π.central (uniformizer K) : ℂ)
  norm_le {z} (hz : z ∈ π.satake) : ‖z‖ ≤ (resCard K : ℝ) ^ rootBound n
  unitary : π.satake.map conj = π.satake.map (·⁻¹)
  dual : π.dual.Spherical
  dual_satake : π.dual.satake = π.satake.map (·⁻¹)
  twist {χ : LocalChar K} (hχ : χ.Unramified) (hu : χ.IsUnitary) :
    (π.detTwist χ hu).Spherical
  twist_satake {χ : LocalChar K} (hχ : χ.Unramified) (hu : χ.IsUnitary) :
    (π.detTwist χ hu).satake = π.satake.map ((χ (uniformizer K) : ℂ) * ·)

/-- The elementary Satake laws for all ranks and nonarchimedean fields. -/
class Law : Prop where
  holds {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] {π : HilbDual (MGL n K)} : π.Spherical → Laws π

end Satake

open Satake

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]
  [IsUltrametricDist K] {π : HilbDual (MGL n K)}

lemma HilbDual.Spherical.laws [Law] (h : π.Spherical) : Laws π :=
  Law.holds h

lemma Satake.Laws.card (h : Laws π) : π.satake.card = n :=
  h.hasSatake.card

lemma Satake.Laws.zero_notMem (h : Laws π) : 0 ∉ π.satake := by
  rw [← Multiset.prod_eq_zero_iff, h.prod_eq]
  exact Units.ne_zero _

lemma Satake.Laws.norm_inv_le (h : Laws π) {z} (hz : z ∈ π.satake) :
    ‖z⁻¹‖ ≤ (resCard K : ℝ) ^ rootBound n := by
  have hm : z⁻¹ ∈ π.satake.map conj := h.unitary.symm ▸ Multiset.mem_map.mpr ⟨_,hz,rfl⟩
  obtain ⟨w,hw,he⟩ := Multiset.mem_map.mp hm
  rw [← he, Complex.norm_conj]
  exact h.norm_le hw

end OAI.NumberTheory.Langlands
