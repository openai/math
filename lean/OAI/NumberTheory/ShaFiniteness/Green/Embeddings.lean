module
public import OAI.NumberTheory.RankCircuits.Place.Basic
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Expectation over embeddings and restriction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits Module Filter

open scoped BigOperators

variable {K L A : Type*} [Field K] [Field L]

def restrictPlace (i : K →+* L) : Place L → Place K
  | .arch v => .arch (v.comp i)
  | .fin v => .fin ⟨v.1,v.2.comp i⟩

variable [NumberField K] [NumberField L] [Field A] [CharZero A] [IsAlgClosed A]

omit [CharZero A] in
lemma card_embeddings_over [Algebra K L] (g : K →+* A) :
    Nat.card {v : L →+* A // v.comp (algebraMap K L) = g} = finrank K L := by
  let := g.toAlgebra
  rw [← AlgHom.card _ _ A, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr {
    toFun v := { v.1 with commutes' := RingHom.congr_fun v.2 }
    invFun v := ⟨v, RingHom.ext v.commutes⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }

lemma expect_embeddings_restrict (i : K →+* L) (f : (K →+* A) → ℝ) :
    (𝔼 v : L →+* A, f (v.comp i)) = 𝔼 v, f v := by
  classical
  let := i.toAlgebra
  change (𝔼 v : L →+* A, f (v.comp (algebraMap K L))) = _
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card]
  rw [← Fintype.sum_fiberwise' _ f, ← finrank_mul_finrank ℚ K L]
  simp only [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card_embeddings_over,
    nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_mul]
  have : 0 < finrank K L := finrank_pos
  rw [mul_comm (finrank ℚ K : ℝ), mul_div_mul_left _ _ (by positivity)]

variable {f : Place K → ℝ}

lemma cofinite_restrict (i : K →+* L) (hf : ∀ᶠ v in cofinite, f v = 0) :
    ∀ᶠ v in cofinite, f (restrictPlace i v) = 0 := by
  rw [cofinite_place, cofinite_finPlace] at hf ⊢
  exact hf.mono fun p hp v => hp (v.comp i)

lemma psum_expect (s : Finset Nat.Primes)
    (hf : ∀ p ∉ s, ∀ v, f (.fin ⟨p,v⟩) = 0) :
    psum f = (𝔼 v, f (.arch v)) + ∑ p ∈ s, 𝔼 v, f (.fin ⟨p,v⟩) := by
  rw [psum_finite s hf]
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    add_div, Finset.sum_div]

lemma psum_restrict (i : K →+* L) (hf : ∀ᶠ v in cofinite, f v = 0) :
    psum (fun v => f (restrictPlace i v)) = psum f := by
  rw [cofinite_place,cofinite_finPlace,eventually_cofinite] at hf
  have h : ∀ p ∉ hf.toFinset, ∀ v, f (.fin ⟨p,v⟩) = 0 := by simp
  rw [psum_expect hf.toFinset (fun p hp v => h p hp (v.comp i)), psum_expect _ h]
  exact congrArg₂ (·+·) (expect_embeddings_restrict i fun v => f (.arch v))
    (Finset.sum_congr rfl fun p _ => expect_embeddings_restrict i fun v => f (.fin ⟨p,v⟩))

end OAI.NumberTheory.ShaFiniteness
