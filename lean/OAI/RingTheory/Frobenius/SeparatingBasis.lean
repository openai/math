module

public import OAI.RingTheory.Frobenius.FieldExtension
public import OAI.RingTheory.Frobenius.AlgebraicIndependence
public import OAI.RingTheory.Frobenius.Localization
public import OAI.RingTheory.Dimension.FiniteType

/-!
# p-rank versus transcendence degree

For a finitely generated field extension, the p-rank increases by the
transcendence degree (`pRank_eq_add_enatTrdeg`). In general the right-hand
side gives an upper bound.

In particular, for a finitely generated extension of a perfect field
the p-rank is the transcendence degree (`pRank_eq_enatTrdeg`), and a p-basis
is the same as a separating transcendence basis
(`isPBasis_iff_isTranscendenceBasis_and_isSeparable`).
-/

public noncomputable section

namespace OAI.RingTheory.Frobenius

open OAI.RingTheory.Dimension

open IntermediateField

variable {p : ℕ} [Fact p.Prime] {k K : Type*} [Field k] [CharP k p] [Field K] [Algebra k K]
variable {ι σ : Type*} [Finite ι] [Finite σ] {x : ι → k} {y : σ → K}

/-! ## p-rank -/

section
variable (p k K)

theorem pRank_eq_zero_iff : pRank p k = 0 ↔ PerfectRing k p := by
  rw [← isPBasis_iff_perfectRing (x := (Fin.elim0 : Fin 0 → k))]
  refine ⟨fun h => (isPIndependent_field_empty p _).isPBasis (h.le.trans bot_le),
    fun h => ?_⟩
  rw [h.pRank_eq, Nat.card_fin, Nat.cast_zero]

theorem pRank_eq_zero [PerfectRing k p] : pRank p k = 0 :=
  (pRank_eq_zero_iff p k).mpr inferInstance

variable (σ) in
theorem pRank_fractionRing_mvPolynomial :
    pRank p (FractionRing (MvPolynomial σ k)) = pRank p k + Nat.card σ := by
  let R := MvPolynomial σ k
  let F := FractionRing R
  have := charP_of_injective_algebraMap (algebraMap k F).injective p
  change pRank p F = _
  by_cases hf : pRank p k = ⊤
  · have hle : pRank p k ≤ pRank p F := by
      rw [pRank_le_iff]
      intro n x hx
      have h := ((hx.mvPolynomial σ).localization (nonZeroDivisors R) F).card_le_pRank
      rw [Nat.card_sum, Nat.card_fin, Nat.cast_add] at h
      exact le_self_add.trans h
    rw [hf] at hle ⊢
    rw [top_unique hle, top_add]
  obtain ⟨n, x, hx⟩ := exists_isPBasis_of_finite_pRank hf
  have h := (hx.mvPolynomial σ).localization (nonZeroDivisors R) F
  rw [h.pRank_eq, hx.pRank_eq, Nat.card_sum, Nat.cast_add]

variable {k K} in
theorem pRank_adjoin (hy : AlgebraicIndependent k y) :
    pRank p (adjoin k (Set.range y)) = pRank p k + Nat.card σ :=
  (pRank_ringEquiv p hy.aevalEquivField.symm.toRingEquiv).trans
    (pRank_fractionRing_mvPolynomial p k σ)

theorem pRank_le_add_enatTrdeg : pRank p K ≤ pRank p k + enatTrdeg k K := by
  by_cases hf : enatTrdeg k K = ⊤
  · rw [hf, add_top]; exact le_top
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hf
  obtain ⟨y, hy⟩ := exists_isTranscendenceBasis_fin hn.symm
  let E := adjoin k (Set.range y)
  have := charP_of_injective_algebraMap (algebraMap k E).injective p
  have : Algebra.IsAlgebraic E K := hy.isAlgebraic_field
  rw [enatTrdeg_eq_card hy, ENat.card_eq_coe_natCard, ← pRank_adjoin p hy.1]
  exact pRank_le_of_isAlgebraic p E K

theorem pRank_le_enatTrdeg [PerfectRing k p] : pRank p K ≤ enatTrdeg k K := by
  simpa only [pRank_eq_zero p k, zero_add] using pRank_le_add_enatTrdeg p k K

variable [Algebra.EssFiniteType k K]

theorem pRank_eq_add_enatTrdeg : pRank p K = pRank p k + enatTrdeg k K := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (enatTrdeg_lt_top k K).ne
  obtain ⟨y, hy⟩ := exists_isTranscendenceBasis_fin hn.symm
  let E := adjoin k (Set.range y)
  have := charP_of_injective_algebraMap (algebraMap k E).injective p
  have : Module.Finite E K := finite_of_isTranscendenceBasis hy
  rw [enatTrdeg_eq_card hy, ENat.card_eq_coe_natCard, ← pRank_adjoin p hy.1]
  exact pRank_eq_of_finite p E K

theorem pRank_eq_enatTrdeg [PerfectRing k p] : pRank p K = enatTrdeg k K := by
  rw [pRank_eq_add_enatTrdeg p k K, pRank_eq_zero p k, zero_add]

theorem pRank_lt_top [PerfectRing k p] : pRank p K < ⊤ := by
  rw [pRank_eq_enatTrdeg p k K]
  exact enatTrdeg_lt_top k K

end

/-! ## Separating transcendence bases -/

theorem IsPSpanning.isSeparable_intermediateField
    (hy : IsPSpanning p y) (E : IntermediateField k K)
    [Algebra.EssFiniteType E K]
    (hm : ∀ i, y i ∈ E) :
    Algebra.IsSeparable E K := by
  have := charP_of_injective_algebraMap (algebraMap k E).injective p
  let z (i : σ) : E := ⟨y i, hm i⟩
  exact IsPSpanning.isSeparable (x := z) hy

variable (k) in
theorem IsPSpanning.isSeparable_adjoin [Algebra.EssFiniteType k K]
    (hy : IsPSpanning p y) :
    Algebra.IsSeparable (adjoin k (Set.range y)) K := by
  have := Algebra.EssFiniteType.of_comp k (adjoin k (Set.range y)) K
  exact hy.isSeparable_intermediateField _ fun i => subset_adjoin _ _ ⟨i, rfl⟩

open MvPolynomial in
/-- Extend a p-basis along a separating transcendence basis. -/
theorem IsPBasis.of_isSeparable_adjoin
    (hx : IsPBasis p x) (hy : AlgebraicIndependent k y)
    (hs : Algebra.IsSeparable (adjoin k (Set.range y)) K) :
    IsPBasis p (Sum.elim (fun i => algebraMap k K (x i)) y) := by
  let R := MvPolynomial σ k
  let F := FractionRing R
  let E := adjoin k (Set.range y)
  have : Algebra.IsSeparable E K := hs
  have := charP_of_injective_algebraMap (algebraMap k E).injective p
  let e : F ≃ₐ[k] E := hy.aevalEquivField
  have he (P : R) : algebraMap E K (e (algebraMap R F P)) = aeval y P :=
    hy.aevalEquivField_algebraMap_apply_coe P
  have hz := ((hx.mvPolynomial σ).localization (nonZeroDivisors R) F).map e e.bijective
  have heq : Sum.elim (fun i => algebraMap k K (x i)) y =
      fun i => algebraMap E K (e (algebraMap R F
        (Sum.elim (fun j => C (x j)) X i))) := by
    funext i
    rw [he]
    cases i with
    | inl j => exact (aeval_C y (x j)).symm
    | inr j => exact (aeval_X (R := k) y j).symm
  rw [heq]
  exact hz.of_isSeparable K

theorem IsPBasis.sum_iff [Algebra.EssFiniteType k K]
    (hx : IsPBasis p x) :
    IsPBasis p (Sum.elim (fun i => algebraMap k K (x i)) y) ↔
      IsTranscendenceBasis k y ∧ Algebra.IsSeparable (adjoin k (Set.range y)) K := by
  refine ⟨fun h => ?_, fun hy => hx.of_isSeparable_adjoin hy.1.1 hy.2⟩
  have hi := h.independent.algebraicIndependent_of_sum hx.spanning
  let E := adjoin k (Set.range y)
  have := Algebra.EssFiniteType.of_comp k E K
  have : Algebra.IsSeparable E K := by
    apply h.spanning.isSeparable_intermediateField
    rintro (i | j)
    · exact E.algebraMap_mem (x i)
    · exact subset_adjoin _ _ ⟨j, rfl⟩
  rw [hi.isTranscendenceBasis_iff_isAlgebraic, isAlgebraic_adjoin_iff_fieldAdjoin]
  exact ⟨inferInstanceAs (Algebra.IsAlgebraic E K), this⟩

variable [PerfectRing k p]

variable (p) in
theorem isPBasis_of_isSeparable_adjoin (hy : AlgebraicIndependent k y)
    (hs : Algebra.IsSeparable (adjoin k (Set.range y)) K) :
    IsPBasis p y :=
  ((isPBasis_of_perfectRing p (Fin.elim0 : Fin 0 → k)).of_isSeparable_adjoin hy hs).reindex
    (Equiv.emptySum (Fin 0) σ).symm

variable [Algebra.EssFiniteType k K]

variable (k) in
theorem IsPBasis.isTranscendenceBasis (hy : IsPBasis p y) :
    IsTranscendenceBasis k y := by
  have := hy.spanning.isSeparable_adjoin k
  rw [(hy.independent.algebraicIndependent k).isTranscendenceBasis_iff_isAlgebraic,
      isAlgebraic_adjoin_iff_fieldAdjoin]
  infer_instance

variable (p k) in
theorem isPBasis_iff_isTranscendenceBasis_and_isSeparable :
    IsPBasis p y ↔
      IsTranscendenceBasis k y ∧ Algebra.IsSeparable (adjoin k (Set.range y)) K :=
  ⟨fun h => ⟨h.isTranscendenceBasis k, h.spanning.isSeparable_adjoin k⟩,
    fun h => isPBasis_of_isSeparable_adjoin p h.1.1 h.2⟩

end OAI.RingTheory.Frobenius
