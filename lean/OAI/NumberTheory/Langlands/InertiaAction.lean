module

public import OAI.NumberTheory.Langlands.Ram.Lower
public import OAI.NumberTheory.Langlands.ResidueGal
public import OAI.NumberTheory.Langlands.LocalFieldDegree
import OAI.NumberTheory.Langlands.ResidueGalSurjective

/-!
# Inertia via residue action
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open IsLocalRing

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

section
variable (L : Type) [NormedField L] [IsUltrametricDist L]
    [Algebra K L] [NormSMulClass K L] [Algebra.IsAlgebraic K L]

lemma residueGal_eq_one (σ : Gal(L/K)) :
    residueGal K L σ = 1 ↔ ∀ x : integers L, ‖σ x - x‖ < 1 := by
  have h (x : integers L) :
      residueGal K L σ (residue _ x) = residue _ x ↔ ‖σ x - x‖ < 1 := by
    rw [residueGal_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      integers.mem_maximalIdeal]
    change ‖(integers.gal K L σ x : L) - x‖ < 1 ↔ _
    rw [integers.coe_gal]
  constructor
  · exact fun e x ↦ (h x).mp (by rw [e]; rfl)
  · intro e
    ext y
    obtain ⟨x, rfl⟩ := residue_surjective y
    exact (h x).mpr (e x)

end

lemma AbsGal.mem_inertia_iff (σ : AbsGal K) :
    σ ∈ AbsGal.inertia K ↔ ∀ x : integers (AlgClosure K), ‖σ x - x‖ < 1 := by
  rw [mem_inertia, ← residueGal_eq_one, residueGal_eq_frob]
  exact (map_eq_one_iff _ (ZHat.frob_injective ..)).symm

lemma Ram.inertia_eq_ker (L : Type)
    [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    [Algebra K L] [NormSMulClass K L] [Algebra.IsAlgebraic K L] :
    Ram.inertia K L = (residueGal K L).ker := by
  ext σ
  rw [Ram.mem_inertia_iff, ← residueGal_eq_one]
  rfl

end OAI.NumberTheory.Langlands
