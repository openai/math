module

public import OAI.ArithmeticGeometry.Langlands.PEmbedding
public import OAI.NumberTheory.Langlands.LField.Basic
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.LocalFieldBase
import OAI.NumberTheory.Langlands.Uniformizer
import Mathlib.FieldTheory.Galois.Infinite
import OAI.NumberTheory.Langlands.GeoDescent

/-!
# Separating pullback norms of p-adic embeddings

Given two embeddings from the algebraic numbers (possibly to the same coefficient
field), we can adjust the second off a prescribed finite extension so that the two
induced norms are distinct. We use this to combine the same-prime and distinct-prime
cases of comparison statements.

Elementary proof: construct x satisfying x(1−x)=a with a small at the target prime
but with a simple pole at an auxiliary prime. The two roots can be swapped and have
different norms.
-/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

open IsUltrametricDist

variable {p : ℕ} [Fact p.Prime]

private lemma no_pole {K : Type} [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] {x y : K}
    (h : x + y = 1) (hxy : ‖x‖ * ‖y‖ = ‖(uniformizer K : K)‖⁻¹) : False := by
  have hu := norm_pos_iff.mpr (uniformizer K).ne_zero
  have hl := (one_lt_inv₀ hu).mpr (norm_uniformizer_lt_one K)
  rw [← hxy] at hl
  have hm : 1 < max ‖x‖ ‖y‖ := by
    by_contra! hm
    rw [max_le_iff] at hm
    exact hl.not_ge ((mul_le_of_le_one_left (norm_nonneg _) hm.1).trans hm.2)
  have he : ‖y‖ = ‖x‖ := by
    symm
    apply norm_eq_of_add_norm_lt_max
    rwa [h, norm_one]
  rw [he, max_self] at hm
  have hi : 0 < ord K x⁻¹ := ord_pos.mpr (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hm)
  have hi' : 1 ≤ ord K x⁻¹ := by
    generalize ord K x⁻¹ = z at hi ⊢
    cases z with
    | top => exact le_top
    | coe z =>
      exact_mod_cast (show 1 ≤ z from Int.add_one_le_iff.mpr (by exact_mod_cast hi))
  rw [← ord_uniformizer K, ord_le_ord, norm_inv] at hi'
  have hh := one_div_le_one_div_of_le (inv_pos.mpr (zero_lt_one.trans hm)) hi'
  rw [one_div, one_div, inv_inv, ← hxy, he] at hh
  exact hh.not_gt (lt_mul_of_one_lt_right (zero_lt_one.trans hm) hm)

private lemma exists_small {E : Type} [Field E] [NumberField E] (i : E →+* QpBar p) :
    ∃ a : E, ‖i a‖ < 1 ∧ ∀ y : E, y * (1 - y) ≠ a := by
  have hp : p.Prime := Fact.out
  obtain ⟨q, hq⟩ := exists_ne (α := Nat.Primes) (⟨p, hp⟩ : Nat.Primes)
  obtain ⟨v, rfl⟩ := FinPlace.p_surjective (K := E) q
  let j := algebraMap E v.Comp
  let b := (uniformizer v.Comp : v.Comp)⁻¹
  have hcop := (Nat.coprime_primes v.p.property hp).mpr (fun h => hq (Subtype.ext h))
  have hn : ‖(p : v.Comp)‖ = 1 := by
    refine norm_natCast_one_of_coprime _ ?_ hcop
    rw [← map_natCast j, Place.norm_algebraMap, v.abv_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.p.property.one_lt)
  obtain ⟨u, hu⟩ := v.toPlace.denseRange.exists_dist_lt b
    (norm_pos_iff.mpr (inv_ne_zero (uniformizer v.Comp).ne_zero))
  have he : ‖j u‖ = ‖b‖ := by
    rw [← norm_neg (j u)]
    symm
    refine norm_eq_of_add_norm_lt_max (lt_of_lt_of_le ?_ (le_max_left ..))
    rw [← sub_eq_add_neg, ← dist_eq_norm_sub]
    exact hu
  have ht : ‖(p : QpBar p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (QpBar p)), norm_algebraMap'', Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have ht' := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ht).mul_const ‖i u‖
  rw [zero_mul] at ht'
  obtain ⟨n, hn'⟩ := (ht'.eventually_lt_const zero_lt_one).exists
  refine ⟨p ^ n * u, ?_, ?_⟩
  · rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow]
    exact hn'
  intro y hy
  refine no_pole (x := j y) (y := j (1 - y)) (by rw [← map_add, add_sub_cancel, map_one]) ?_
  rw [← norm_mul, ← map_mul, hy, map_mul, map_pow, map_natCast, norm_mul, norm_pow, hn, he,
    one_pow, one_mul]
  exact norm_inv _

/-- There is an automorphism fixing E that changes the induced norm. -/
theorem exists_twist_norm (i : AlgClosure ℚ →+* QpBar p) (E : LField) :
    ∃ σ : AlgClosure ℚ ≃ₐ[ℚ] AlgClosure ℚ, (∀ y ∈ E.subfield, σ y = y) ∧
      ∃ x, ‖i (σ x)‖ ≠ ‖i x‖ := by
  obtain ⟨a, ha, hp⟩ := exists_small (i.comp E.emb)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 4 * E.emb a) (n := 2) (by decide)
  let x := (1 - z) / 2
  have hx : x * (1 - x) = E.emb a := by
    unfold x
    linear_combination -hz / 4
  have hne : x ∉ E.subfield := by
    intro h
    obtain ⟨y, hy⟩ := LField.mem_subfield.mp h
    refine hp y (E.emb.injective ?_)
    rw [map_mul, map_sub, map_one, hy, hx]
  rw [← InfiniteGalois.fixedField_fixingSubgroup E.subfield] at hne
  rw [IntermediateField.mem_fixedField_iff] at hne
  push Not at hne
  obtain ⟨σ, hσ, hmove⟩ := hne
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  refine ⟨σ, hσ, x, fun he => ?_⟩
  have hy : σ x * (1 - σ x) = E.emb a := by
    simpa only [map_mul, map_sub, map_one, hσ _ (E.emb_mem_subfield a)] using
      congrArg σ hx
  have hs : 1 - x = σ x := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (σ x - x) * (1 - x - σ x) = 0 by
      linear_combination hy - hx)).resolve_left (sub_ne_zero.mpr hmove)
  rw [RingHom.comp_apply, ← hx, map_mul, norm_mul, hs, he] at ha
  have hle := norm_add_le_max (i x) (i (σ x))
  rw [he, max_self, ← hs, ← map_add, add_sub_cancel, map_one, norm_one] at hle
  exact ha.not_ge (one_le_mul_of_one_le_of_one_le hle hle)

variable {p' : ℕ} [Fact p'.Prime]

/-- Adjust off a prescribed finite field so as to differ from another embedding in norm. -/
theorem exists_change_norm_ne (i : AlgClosure ℚ →+* QpBar p)
    (i' : AlgClosure ℚ →+* QpBar p') (E : LField) :
    ∃ j : AlgClosure ℚ →+* QpBar p', (∀ y ∈ E.subfield, j y = i' y) ∧
      ∃ x, ‖i x‖ ≠ ‖j x‖ := by
  by_cases h : ∃ x, ‖i x‖ ≠ ‖i' x‖
  · exact ⟨i', fun _ _ => rfl, h⟩
  push Not at h
  obtain ⟨σ, hσ, x, hx⟩ := exists_twist_norm i' E
  exact ⟨i'.comp (σ : AlgClosure ℚ →+* AlgClosure ℚ),
    fun y hy => congrArg i' (hσ y hy), x, (h x).trans_ne hx.symm⟩

open Filter in
theorem eventually_place_ne_of_norm_ne {i : AlgClosure ℚ →+* QpBar p}
    {i' : AlgClosure ℚ →+* QpBar p'} (h : ∃ x, ‖i x‖ ≠ ‖i' x‖) :
    ∀ᶠ E : LField in atTop, ∀ (v v' : FinPlace E)
      (τ : PEmbedding p v.Comp) (τ' : PEmbedding p' v'.Comp),
      pEmbeddingRes ⟨v, τ⟩ = i.comp E.emb →
      pEmbeddingRes ⟨v', τ'⟩ = i'.comp E.emb → v ≠ v' := by
  obtain ⟨x, hx⟩ := h
  filter_upwards [LField.eventually_mem_subfield x] with E hE v v' τ τ' hv hv' he
  subst v'
  obtain ⟨y, rfl⟩ := LField.mem_subfield.mp hE
  apply hx
  change ‖i.comp E.emb y‖ = ‖i'.comp E.emb y‖
  rw [← hv, ← hv', norm_pEmbeddingRes, norm_pEmbeddingRes]

end OAI.NumberTheory.Langlands
