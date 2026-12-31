module

public import Mathlib.NumberTheory.NumberField.CMField
import OAI.FieldTheory.Langlands.Fixed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Largest totally real or CM subfield

For any algebraic number field (possibly infinite), or more generally characteristic-zero
field admitting a complex embedding, `maximalCM` is the largest totally real or CM subfield
algebraic over ℚ. Its elements are the algebraic elements `x` for which a second element `y`
serves as complex conjugate under **all** complex embeddings at once.

Used for coefficient and label fields (Papers 7 and 8).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open FieldTheory.Langlands

open NumberField
open scoped ComplexConjugate

variable (K : Type) [Field K] [CharZero K]

/-- The largest totally real or CM algebraic subfield (when K has a complex embedding). -/
def maximalCM : IntermediateField ℚ K where
  carrier := {x | IsAlgebraic ℚ x ∧ ∃ y : K, ∀ σ : K →+* ℂ, σ y = conj (σ x)}
  zero_mem' := ⟨isAlgebraic_zero, 0, by simp⟩
  one_mem' := ⟨isAlgebraic_one, 1, by simp⟩
  add_mem' := by
    rintro a b ⟨ha, a', h⟩ ⟨hb, b', h'⟩
    exact ⟨ha.add hb, a' + b', by simp [h, h']⟩
  mul_mem' := by
    rintro a b ⟨ha, a', h⟩ ⟨hb, b', h'⟩
    exact ⟨ha.mul hb, a' * b', by simp [h, h']⟩
  inv_mem' := by
    rintro a ⟨ha, a', h⟩
    exact ⟨ha.inv, a'⁻¹, by simp [h]⟩
  algebraMap_mem' q := ⟨isAlgebraic_algebraMap _, algebraMap ℚ K q, by simp⟩

variable {K} {L : Type} [Field L] [CharZero L]

lemma mem_maximalCM {x : K} : x ∈ maximalCM K ↔
    IsAlgebraic ℚ x ∧ ∃ y : K, ∀ σ : K →+* ℂ, σ y = conj (σ x) := Iff.rfl

instance : Algebra.IsAlgebraic ℚ (maximalCM K) where
  isAlgebraic x := (isAlgebraic_algHom_iff (maximalCM K).val Subtype.val_injective).mp x.property.1

lemma map_mem_maximalCM (f : K →+* L) {x : K} (h : x ∈ maximalCM K) :
    f x ∈ maximalCM L := by
  obtain ⟨hx, y, hy⟩ := h
  exact ⟨hx.algHom f.toRatAlgHom, f y, fun σ => hy (σ.comp f)⟩

lemma conj_eq_of_mem_maximalCM {z : ℂ} (h : z ∈ maximalCM ℂ) (e : ℂ ≃+* ℂ) :
    e (conj z) = conj (e z) := by
  obtain ⟨-, y, hy⟩ := h
  rw [← show y = conj z from hy (RingHom.id ℂ)]
  exact hy e

open Cardinal in
private lemma of_complex_countable [Countable K] (σ : K →+* ℂ) {x : K}
    (h : σ x ∈ maximalCM ℂ) : x ∈ maximalCM K := by
  obtain ⟨y, hy⟩ := mem_complex_range_of_fixed σ (conj (σ x))
    (fun e he => (conj_eq_of_mem_maximalCM h e).trans (by rw [he]))
  refine ⟨(isAlgebraic_algHom_iff σ.toRatAlgHom σ.injective).mp h.1, y, fun τ => ?_⟩
  obtain ⟨e, he⟩ := exists_countable_comparison σ τ (mk_complex.symm ▸ aleph0_lt_continuum) rfl
  rw [← he y, ← he x, hy]
  exact conj_eq_of_mem_maximalCM h e

lemma of_complex_mem_maximalCM (σ : K →+* ℂ) {x : K}
    (h : σ x ∈ maximalCM ℂ) : x ∈ maximalCM K := by
  let A := algebraicClosure ℚ K
  let i : A →+* K := A.val.toRingHom
  have : Algebra.IsAlgebraic ℚ A := algebraicClosure.isAlgebraic ℚ K
  have := countable_of_isAlgebraic ℚ A
  let a : A := ⟨x, mem_algebraicClosure_iff.mpr
    ((isAlgebraic_algHom_iff σ.toRatAlgHom σ.injective).mp h.1)⟩
  exact map_mem_maximalCM i (of_complex_countable (σ.comp i) (x := a) h)

lemma map_mem_maximalCM_iff [h : Nonempty (L →+* ℂ)] (f : K →+* L) {x : K} :
    f x ∈ maximalCM L ↔ x ∈ maximalCM K := by
  obtain ⟨τ⟩ := h
  exact ⟨fun hx => of_complex_mem_maximalCM (τ.comp f) (map_mem_maximalCM τ hx),
    map_mem_maximalCM f⟩

lemma intermediate_le_maximalCM (E : IntermediateField ℚ K)
    (h : maximalCM E = ⊤) : E ≤ maximalCM K := by
  rintro x hx
  exact map_mem_maximalCM E.val.toRingHom (x := ⟨x, hx⟩) (by rw [h]; trivial)

lemma intermediate_le_maximalCM_iff [Nonempty (K →+* ℂ)] (E : IntermediateField ℚ K) :
    E ≤ maximalCM K ↔ maximalCM E = ⊤ :=
  ⟨fun h => top_unique fun x _ => (map_mem_maximalCM_iff E.val.toRingHom).mp (h x.property),
    intermediate_le_maximalCM E⟩

theorem exists_cmConj [h : Nonempty (K →+* ℂ)] (top : maximalCM K = ⊤) :
    ∃ c : K ≃ₐ[ℚ] K, ∀ (σ : K →+* ℂ) x, σ (c x) = conj (σ x) := by
  have h' (x : K) := (mem_maximalCM (x := x)).mp (by rw [top]; trivial)
  choose c hc using fun x => (h' x).2
  obtain ⟨σ⟩ := h
  have hinv (x : K) : c (c x) = x := σ.injective (by rw [hc, hc, starRingEnd_self_apply])
  let e : K ≃+* K :=
    { toFun := c
      invFun := c
      left_inv := hinv
      right_inv := hinv
      map_add' := fun _ _ => σ.injective (by simp [hc])
      map_mul' := fun _ _ => σ.injective (by simp [hc]) }
  exact ⟨{ e with commutes' := e.toRingHom.toRatAlgHom.commutes }, fun φ x => hc x φ⟩

open ComplexEmbedding

theorem real_or_CM_of_maximalCM_top [h : Nonempty (K →+* ℂ)] (top : maximalCM K = ⊤) :
    IsTotallyReal K ∨ IsCMField K := by
  obtain ⟨c, hc⟩ := exists_cmConj top
  obtain ⟨σ⟩ := h
  have hconj (φ : K →+* ℂ) : IsConj φ c := RingHom.ext fun x => (hc φ x).symm
  have hiff (φ : K →+* ℂ) : c ≠ 1 ↔ ¬IsReal φ := isConj_ne_one_iff (hconj φ)
  by_cases ht : c = 1
  · left
    exact ⟨fun v => InfinitePlace.isReal_iff.mpr (not_iff_not.mp (hiff _) |>.mp ht)⟩
  right
  have : IsTotallyComplex K := ⟨fun v => InfinitePlace.isComplex_iff.mpr ((hiff _).mp ht)⟩
  let G := Subgroup.zpowers c
  have hcard : Nat.card G = 2 := (Nat.card_zpowers _).trans
    (orderOf_isConj_two_of_ne_one (hconj σ) ht)
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  let := Fintype.ofFinite G
  have hfixed : maximalRealSubfield K = FixedPoints.subfield G K := by
    ext x
    rw [mem_maximalRealSubfield_iff]
    constructor
    · intro hx
      have hstab : G ≤ MulAction.stabilizer _ x := Subgroup.zpowers_le.mpr
        (MulAction.mem_stabilizer_iff.mpr (σ.injective ((hc σ x).trans (hx σ))))
      exact fun g => MulAction.mem_stabilizer_iff.mp (hstab g.property)
    · intro hx φ
      have : c x = x := hx ⟨c, Subgroup.mem_zpowers _⟩
      exact (hc φ x).symm.trans (congrArg φ this)

  refine { is_quadratic := ⟨?_⟩ }
  rw [hfixed, FixedPoints.finrank_eq_card, ← Nat.card_eq_fintype_card, hcard]

theorem maximalCM_top_of_real [Algebra.IsAlgebraic ℚ K] [IsTotallyReal K] :
    maximalCM K = ⊤ := by
  have hm : maximalRealSubfield K = ⊤ := IsTotallyReal.maximalRealSubfield_eq_top
  apply top_unique
  intro x _
  have hx := (mem_maximalRealSubfield_iff x).mp (by rw [hm]; trivial)
  exact ⟨Algebra.IsAlgebraic.isAlgebraic _, x, fun σ => (hx σ).symm⟩

theorem maximalCM_top_of_CM [Algebra.IsAlgebraic ℚ K] [IsCMField K] :
    maximalCM K = ⊤ :=
  top_unique fun x _ => ⟨Algebra.IsAlgebraic.isAlgebraic _, IsCMField.complexConj K x,
    fun σ => IsCMField.complexEmbedding_complexConj K σ x⟩

theorem maximalCM_eq_top_iff [Algebra.IsAlgebraic ℚ K] :
    maximalCM K = ⊤ ↔ IsTotallyReal K ∨ IsCMField K := by
  refine ⟨real_or_CM_of_maximalCM_top, ?_⟩
  rintro (h | h)
  · exact maximalCM_top_of_real
  · exact maximalCM_top_of_CM

theorem isCM_of_contains_CM [Nonempty (K →+* ℂ)] [IsCMField L]
    (top : maximalCM K = ⊤) (i : L →+* K) : IsCMField K := by
  rcases real_or_CM_of_maximalCM_top top with h|h
  · obtain ⟨σ⟩ := ‹Nonempty (K →+* ℂ)›
    exact False.elim (IsTotallyComplex.complexEmbedding_not_isReal (σ.comp i)
      ((IsTotallyReal.complexEmbedding_isReal σ).comp i))
  exact h

/-- Canonical complex conjugation of a totally real or CM field. -/
noncomputable def cmConj [Nonempty (K →+* ℂ)] (top : maximalCM K = ⊤) :
    K ≃ₐ[ℚ] K :=
  Classical.choose (exists_cmConj top)

theorem embedding_cmConj [Nonempty (K →+* ℂ)] (top : maximalCM K = ⊤)
    (σ : K →+* ℂ) (x : K) : σ (cmConj top x) = conj (σ x) :=
  Classical.choose_spec (exists_cmConj top) σ x

@[simp] theorem cmConj_involution [Nonempty (K →+* ℂ)] (top : maximalCM K = ⊤) (x : K) :
    cmConj top (cmConj top x) = x := by
  obtain ⟨σ⟩ := ‹Nonempty (K →+* ℂ)›
  exact σ.injective (by rw [embedding_cmConj, embedding_cmConj, starRingEnd_self_apply])

theorem map_cmConj [Nonempty (K →+* ℂ)] [Nonempty (L →+* ℂ)]
    (h : maximalCM K = ⊤) (g : maximalCM L = ⊤)
    (i : K →+* L) (x : K) : i (cmConj h x) = cmConj g (i x) := by
  obtain ⟨σ⟩ := ‹Nonempty (L →+* ℂ)›
  apply σ.injective
  rw [embedding_cmConj]
  exact embedding_cmConj h (σ.comp i) _

lemma mem_maximalCM_of_norm_sq {x : K} (hx : IsAlgebraic ℚ x) (q : ℚ)
    (h : ∀ σ : K →+* ℂ, ‖σ x‖ ^ 2 = q) :
    x ∈ maximalCM K := by
  by_cases hx0 : x = 0
  · exact hx0 ▸ (maximalCM K).zero_mem
  refine ⟨hx, (q : K) / x, fun σ => ?_⟩
  rw [map_div₀, map_ratCast, div_eq_iff ((map_ne_zero σ).mpr hx0),
    Complex.conj_mul', ← Complex.ofReal_pow, h σ, Complex.ofReal_ratCast]

end OAI.NumberTheory.Langlands
