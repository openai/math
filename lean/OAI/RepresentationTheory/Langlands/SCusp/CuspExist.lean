module

public import OAI.NumberTheory.Langlands.BZ.Segment

/-!
# Supercuspidal representations with trivial center

Interface used in Paper 6.
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open BZ

class CuspExist : Prop where
  /-- A compact-open-subgroup character trivial on scalars but detecting every
  conjugate of every proper standard unipotent radical (binary block cut). -/
  test (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] (n : ℕ) :
    ∃ (H : OpenSubgroup (MGL n K)) (χ : H →ₜ* ℂˣ), IsCompact (H : Set (MGL n K)) ∧
      (∀ (x : H) (z : Kˣ), x.val = MGL.scalar (Fin n) z → χ x = 1) ∧
      ∀ (a b : ℕ) (h : a+b=n), 0 < a → 0 < b → ∀ g : MGL n K,
        ∃ x : H, g * x.val * g⁻¹ ∈ (Blocks.bin a b h).unipotent K ∧ χ x ≠ 1
  /-- Existence of unitary supercuspidals with trivial central character. -/
  cusp (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      {n : ℕ} (hn : 0 < n) :
    ∃ σ : UPCusp K, σ.rank = n ∧ σ.central = 1

end OAI.RepresentationTheory.Langlands.SCusp
