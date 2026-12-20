module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Passive

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Analytic Polynomial IntermediateField

noncomputable abbrev dim (L : Subfield ℂ) := Module.finrank ℚ L


lemma adjoin_root (L : Subfield ℂ) [NumberField L] {n : ℕ} (hn : n ≠ 0) {x : ℂ}
    (hx : x^n ∈ L) :
    ∃ E : Subfield ℂ, NumberField E ∧ L ≤ E ∧ x ∈ E ∧ dim E ≤ dim L * n := by
  have hm := monic_X_pow_sub_C (⟨x^n,hx⟩ : L) hn
  have hz : aeval x (Polynomial.X^n - C (⟨x^n,hx⟩ : L)) = 0 := by
    rw [map_sub,map_pow,aeval_X,aeval_C]; exact sub_self _
  have hi : IsIntegral L x := ⟨_,hm,hz⟩
  have := adjoin.finiteDimensional hi
  let E := (↥L)⟮x⟯
  refine ⟨E.toSubfield, NumberField.of_module_finite L E,
    fun y h => E.algebraMap_mem ⟨y,h⟩, mem_adjoin_simple_self _ _, ?_⟩
  change Module.finrank ℚ E ≤ Module.finrank ℚ L * n
  rw [← Module.finrank_mul_finrank ℚ L E, adjoin.finrank hi]
  apply Nat.mul_le_mul_left
  simpa using natDegree_le_of_dvd (minpoly.dvd L x hz) hm.ne_zero

lemma adjoin_mu (L : Subfield ℂ) [NumberField L] (N : ℕ) [NeZero N] :
    ∃ E : Subfield ℂ, NumberField E ∧ L ≤ E ∧ HasRoots E N ∧ dim E ≤ dim L * N := by
  have h := Complex.isPrimitiveRoot_exp N (NeZero.ne _)
  obtain ⟨E,hE,le,hx,d⟩ := adjoin_root L (NeZero.ne N)
    (x := Complex.exp _) (by rw [h.pow_eq_one]; exact one_mem _)
  exact ⟨E,hE,le,.of_primitive h hx,d⟩

def view (L : Subfield ℂ) : IntermediateField ℚ ℂ :=
  L.toIntermediateField (fun q => by rw [eq_ratCast,Rat.cast_def]; exact div_mem (intCast_mem ..) (natCast_mem ..))

lemma common (K L : Subfield ℂ) [NumberField K] [NumberField L] :
    ∃ E : Subfield ℂ, NumberField E ∧ K ≤ E ∧ L ≤ E := by
  let E := view K ⊔ view L
  have : FiniteDimensional ℚ (view K) := inferInstanceAs (FiniteDimensional ℚ K)
  have : FiniteDimensional ℚ (view L) := inferInstanceAs (FiniteDimensional ℚ L)
  exact ⟨E.toSubfield, NumberField.of_module_finite ℚ E,
    show view K ≤ E from le_sup_left, show view L ≤ E from le_sup_right⟩


lemma field_image (L : Subfield ℂ) [NumberField L] (σ : ℂ →+* ℂ) :
    ∃ E : Subfield ℂ, NumberField E ∧ ∀ x ∈ L, σ x ∈ E := by
  refine ⟨(σ.comp L.subtype).fieldRange, ?_, fun x h => ⟨⟨x,h⟩,rfl⟩⟩
  let f := (σ.comp L.subtype).rangeRestrictField
  refine NumberField.of_ringEquiv L _ (RingEquiv.ofBijective f ⟨f.injective,?_⟩)
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

end OAI.NumberTheory.RankCircuits.XL.GK
