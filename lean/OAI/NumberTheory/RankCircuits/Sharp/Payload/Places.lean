module

public import OAI.NumberTheory.RankCircuits.Analytic.Hartley

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]


abbrev Row := InfinitePlace

def row (σ : Arch K) : Row K := InfinitePlace.mk σ

lemma row_star (σ : Arch K) : row (star σ) = row σ :=
  InfinitePlace.mk_conjugate_eq _

variable [NumberField K]

def dim (K : Type) [Field K] [NumberField K] : ℝ := finrank ℚ K

lemma dim_ge : 1 ≤ dim K := by
  unfold dim
  exact_mod_cast (finrank_pos (R := ℚ) (M := K))

lemma arch_count : (Fintype.card (Arch K) : ℝ) = dim K := by
  rw [dim, Embeddings.card]

lemma row_count : (Fintype.card (Row K) : ℝ) ≤ dim K := by
  rw [← arch_count]
  exact_mod_cast Fintype.card_le_of_injective _ (InfinitePlace.embedding_injective K)

open scoped Classical in
lemma row_filter [IsTotallyComplex K] (v : Row K) :
    (Finset.univ.filter (fun σ => row σ = v)).card = 2 :=
  (InfinitePlace.card_filter_mk_eq v).trans
    (InfinitePlace.mult_isComplex ⟨_, IsTotallyComplex.isComplex v⟩)

lemma row_pair [IsTotallyComplex K] (v : Row K) :
    Nat.card {σ // row σ = v} = 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, row_filter]

lemma tiny_zero (x : 𝓞 K) (h : ∀ σ : Arch K, ‖σ x‖ < 1) : (x : K) = 0 := by
  by_contra hx
  obtain ⟨n, hn, he⟩ := Embeddings.pow_eq_one_of_norm_le_one K ℂ hx x.prop (fun σ => (h σ).le)
  obtain ⟨σ⟩ := (inferInstance : Nonempty (Arch K))
  have ht := pow_lt_one₀ (norm_nonneg _) (h σ) hn.ne'
  rw [← norm_pow, ← map_pow, he, map_one, norm_one] at ht
  exact lt_irrefl _ ht

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
