module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Patching moment certificates (two:p:rank)

Full column rank on the fibers away from `s` gives a left inverse up to a power of `s`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Wronski

open Matrix

variable {S I J : Type} [CommRing S] [Fintype I] [DecidableEq J]

/-- Scalars admitting a scaled left inverse. -/
private def scalars (M : Matrix I J S) : Ideal S where
  carrier := {a | ∃ L : Matrix J I S, L * M = a • 1}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨L, h⟩ ⟨L', h'⟩
    exact ⟨L + L', by rw [Matrix.add_mul, h, h', add_smul]⟩
  smul_mem' := by
    rintro a b ⟨L, h⟩
    exact ⟨a • L, by rw [Matrix.smul_mul, h, smul_assoc]⟩

variable [Fintype J]

private theorem minor_mem (M : Matrix I J S) (e : J → I) :
    (M.submatrix e id).det ∈ scalars M := by
  classical
  let E := (1 : Matrix I I S).submatrix e id
  have eq : E * M = M.submatrix e id := one_submatrix_mul e (Equiv.refl _) M
  exact ⟨(M.submatrix e id).adjugate * E, by rw [Matrix.mul_assoc, eq, adjugate_mul]⟩

theorem patch (M : Matrix I J S) (s : S)
    (fiber : ∀ {K : Type} [Field K] (g : S →+* K), g s ≠ 0 →
      ∃ e : J → I, ((M.map g).submatrix e id).det ≠ 0) :
    ∃ (k : ℕ) (L : Matrix J I S), L * M = s^k • 1 := by
  change s ∈ (scalars M).radical
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨le, hP⟩
  by_contra hs
  -- At this prime, some minor has nonzero determinant.
  let g := (algebraMap (S ⧸ P) (FractionRing (S ⧸ P))).comp (Ideal.Quotient.mk P)
  have zero (x) : g x = 0 ↔ x ∈ P := by
    rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _),
      Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨e, he⟩ := fiber g ((zero s).not.mpr hs)
  have vanishes := (zero _).mpr (le (minor_mem M e))
  rw [g.map_det] at vanishes
  exact he vanishes

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Wronski
