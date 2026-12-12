module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Statement
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.Data.Finsupp.Encodable
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Very general embeddings
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Function

variable {K : Type} [Field K] [CharZero K]
variable {r : ℕ}
local notation "P" => MvPolynomial (Fin r) ℂ


local instance countable_Mv {ι : Type*} [Countable ι] : Countable (MvPolynomial ι ℚ) :=
  AddMonoidAlgebra.coeffEquiv.injective.countable

lemma dense_avoid {E : Set P} (hc : E.Countable) (h : 0 ∉ E) :
    Dense {x | Avoid E x} := by
  have := hc.to_subtype
  let s (p : E) := {x | p.val.eval x ≠ 0}
  refine (dense_iInter_of_isOpen (f := s)
    (fun p => isOpen_ne_fun p.val.continuous_eval continuous_const)
    (fun p => ?_)).mono (fun x hx q hq => Set.mem_iInter.mp hx ⟨q, hq⟩)
  rw [dense_iff_inter_open]
  rintro U ho ⟨x, hx⟩
  obtain ⟨ε, he, hu⟩ := Metric.isOpen_iff.mp ho _ hx
  rw [ball_pi x he] at hu
  by_contra hn
  have eq : p.val = 0 := by
    refine MvPolynomial.funext_set (fun i => Metric.ball (x i) ε)
      (fun i => infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ he)) (fun y hy => ?_)
    rw [map_zero]
    exact not_not.mp (fun ne => hn ⟨y, hu hy, ne⟩)
  exact h (eq ▸ p.prop)


/-- Generic predicate on affine space. -/
def Most (p : (Fin r → ℂ) → Prop) : Prop :=
  ∃ E : Set P, E.Countable ∧ 0 ∉ E ∧ ∀ x, Avoid E x → p x

namespace Most

variable {p q : (Fin r → ℂ) → Prop}

lemma «exists» (h : Most p) : ∃ x, p x := by
  obtain ⟨_, hc, h0, hp⟩ := h
  obtain ⟨x, hx⟩ := (dense_avoid hc h0).nonempty
  exact ⟨x, hp x hx⟩


lemma mono (h : Most p) (g : ∀ x, p x → q x) : Most q := by
  obtain ⟨_, hc, h0, hp⟩ := h
  exact ⟨_, hc, h0, fun x hx => g x (hp x hx)⟩

lemma of_all (h : ∀ x, p x) : Most p :=
  ⟨∅, Set.countable_empty, Set.notMem_empty _, fun x _ => h x⟩

lemma eval_ne {f : P} (hf : f ≠ 0) : Most (fun x => f.eval x ≠ 0) :=
  ⟨{f}, Set.countable_singleton _, hf.symm, fun _ h => h _ rfl⟩

lemma and (h : Most p) (g : Most q) : Most (fun x => p x ∧ q x) := by
  obtain ⟨_, hc, h0, hp⟩ := h
  obtain ⟨_, hc', h0', hq⟩ := g
  exact ⟨_, hc.union hc', not_or.mpr ⟨h0, h0'⟩, fun x hx =>
    ⟨hp x (fun _ hf => hx _ (.inl hf)), hq x (fun _ hf => hx _ (.inr hf))⟩⟩

lemma all {ι : Sort*} [Countable ι] {p : ι → (Fin r → ℂ) → Prop}
    (h : ∀ i, Most (p i)) : Most (fun x => ∀ i, p i x) := by
  choose E hc h0 hp using h
  exact ⟨_, Set.countable_iUnion hc, fun e => by obtain ⟨i, hi⟩ := Set.mem_iUnion.mp e; exact h0 i hi,
    fun x hx i => hp i x (fun _ hf => hx _ (Set.mem_iUnion_of_mem i hf))⟩

lemma ai : Most (fun x : Fin r → ℂ => AlgebraicIndependent ℚ x) := by
  simp_rw [algebraicIndependent_iff]
  apply all
  intro p
  by_cases hp : p = 0
  · exact of_all fun _ _ => hp
  have hm : p.map (algebraMap ℚ ℂ) ≠ 0 := by
    rw [← map_zero (MvPolynomial.map (algebraMap ℚ ℂ))]
    exact (MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective).ne hp
  apply mono (eval_ne hm)
  intro x hx e
  rw [MvPolynomial.eval_map] at hx
  exact (hx e).elim

end Most

lemma exists_embedding (x : Fin r → K) (hx : TBasis x) (E : Set P)
    (hc : E.Countable) (h0 : 0 ∉ E) :
    ∃ s : K →+* ℂ, Avoid E (s ∘ x) := by
  have he : Most (Avoid E) := ⟨_, hc, h0, fun _ => id⟩
  obtain ⟨y, hy, he⟩ := (Most.ai.and he).exists
  obtain ⟨s, hs⟩ := Fields.exists_algHom_tb hx hy
  refine ⟨s.toRingHom, ?_⟩
  rwa [show s.toRingHom ∘ x = y from funext hs]


variable (K) [Algebra.EssFiniteType ℚ K]
open Algebra.EssFiniteType

lemma model_exists : ∃ A : Subalgebra ℚ K, A.FG ∧ IsFractionRing A K := by
  let A := subalgebra ℚ K
  refine ⟨A, A.fg_iff_finiteType.mpr inferInstance, IsLocalization.of_le (submonoid ℚ K) _ ?_ ?_⟩
  · intro x hx
    exact mem_nonZeroDivisors_of_ne_zero (fun e =>
      (IsLocalization.map_units K (⟨x,hx⟩ : submonoid ℚ K)).ne_zero (by simp [e]))
  · intro x hx
    exact isUnit_iff_ne_zero.mpr (fun e => nonZeroDivisors.ne_zero hx (Subtype.ext e))

lemma countable_K : Countable K := by
  obtain ⟨A, h, hf⟩ := model_exists K
  obtain ⟨_, _, _, sur⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp
    (A.fg_iff_finiteType.mp h)
  have := sur.countable
  exact Surjective.countable (f := uncurry (IsLocalization.mk' K (M := nonZeroDivisors A)))
    (fun x => by
      obtain ⟨y,b,e⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors A) x
      exact ⟨(y,b),e⟩)


lemma tbasis_exists : ∃ (r : ℕ) (x : Fin r → K), TBasis x := by
  let s := finset ℚ K
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (s : Set K)) K :=
    IsLocalization.isAlgebraic K (submonoid ℚ K)
  obtain ⟨t, sub, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (s : Set K)
  have := (s.finite_toSet.subset sub).fintype
  exact ⟨_, _, (isTranscendenceBasis_equiv (Fintype.equivFin t).symm).mpr ht⟩

variable {K}

lemma tbasis_in (A : Subalgebra ℚ K) [IsFractionRing A K] :
    ∃ (r : ℕ) (x : Fin r → A), TBasis (Subtype.val ∘ x) := by
  obtain ⟨r, z, hz⟩ := tbasis_exists K
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (A : Set K)) K := by
    rw [Algebra.adjoin_eq]
    exact IsLocalization.isAlgebraic K (nonZeroDivisors A)
  obtain ⟨t, sub, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (A : Set K)
  obtain ⟨e⟩ := Cardinal.eq.mp (hz.cardinalMk_eq ht)
  have he : TBasis (Subtype.val ∘ e) := (isTranscendenceBasis_equiv e).mpr ht
  exact ⟨r, fun i => ⟨_, sub (e i).prop⟩, he⟩


private lemma injFieldFlat {R L : Type} [CommRing R] [IsDomain R] [Field L]
    {f : R →+* L} (hf : Injective f) : f.Flat := by
  rw [← show (IsFractionRing.lift hf).comp (algebraMap R (FractionRing R)) = f from
    RingHom.ext (IsFractionRing.lift_algebraMap hf)]
  apply RingHom.Flat.comp _ (.of_isField (Field.toIsField _) _)
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

private lemma nzd {R B : Type} [CommRing R] [IsDomain R] [CommRing B]
    {f : R →+* B} (hf : f.Flat) {x} (hx : x ≠ 0) : f x ∈ nonZeroDivisors B := by
  let := f.toAlgebra
  have : Module.Flat R B := hf
  rw [mem_nonZeroDivisors_iff_left]
  intro y h
  exact (smul_eq_zero_iff_right hx).mp h

open scoped TensorProduct

omit [Algebra.EssFiniteType ℚ K] in
private lemma flatEval {x : Fin r → K} (hx : AlgebraicIndependent ℚ x) :
    (MvPolynomial.aeval (R := ℂ) (fun i => (1 : ℂ) ⊗ₜ[ℚ] x i)).toRingHom.Flat := by
  let e : P ≃ₐ[ℂ] _ := (MvPolynomial.algebraTensorAlgEquiv ℚ ℂ).symm
  let j : _ →ₐ[ℂ] _ := Algebra.TensorProduct.lTensor ℂ (MvPolynomial.aeval (R := ℚ) x)
  rw [show MvPolynomial.aeval _ = j.comp e.toAlgHom from by ext; simp [j, e]]
  apply RingHom.Flat.comp (.of_bijective e.bijective)
  exact RingHom.Flat.lTensor (S := ℂ) ℂ (injFieldFlat hx)


lemma VeryGeneral.onModel {p} (hp : VeryGeneral (K := K) p) : OnModel p := by
  have := countable_K K
  intro A hfrac
  obtain ⟨r, x, hx⟩ := tbasis_in A
  obtain ⟨E, hc, h0, h⟩ := hp _ _ hx
  let i : A →ₐ[ℚ] ℂ ⊗[ℚ] A := Algebra.TensorProduct.includeRight
  let j := MvPolynomial.aeval (R := ℂ) (fun k => i (x k))
  refine ⟨i '' {a | a ≠ 0} ∪ j '' E, ((Set.to_countable _).image _).union (hc.image _), ?_, ?_⟩
  · let f : _ →ₐ[ℂ] _ := Algebra.TensorProduct.lTensor ℂ A.val
    have hf : Injective f :=
      Module.Flat.lTensor_preserves_injective_linearMap A.val.toLinearMap Subtype.val_injective
    intro e he
    suffices g : f e ∈ nonZeroDivisors _ by
      rw [mem_nonZeroDivisors_iff_left] at *
      exact fun y hy => hf ((g (f y) (by rw [← map_mul, hy, map_zero])).trans (map_zero _).symm)
    rcases he with ⟨a, ha, rfl⟩ | ⟨q, hq, rfl⟩
    · rw [show f (i a) = Algebra.TensorProduct.includeRight (a : K) by simp [f, i]]
      exact ((isUnit_iff_ne_zero.mpr (fun e => ha (Subtype.ext e))).map _).mem_nonZeroDivisors
    · have eq : f.comp j = MvPolynomial.aeval (fun k => 1 ⊗ₜ[ℚ] (x k : K)) := by ext; simp [f,j,i]
      rw [← AlgHom.comp_apply, eq]
      exact nzd (flatEval hx.1) (fun e => h0 (e ▸ hq))

  · intro y hy
    have hi : Injective (y.toRingHom.comp i.toRingHom) :=
      (injective_iff_map_eq_zero _).mpr (fun a he => by
        by_contra ha; exact hy _ (.inl ⟨a, ha, rfl⟩) he)
    refine ⟨⟨_, IsFractionRing.lift_algebraMap hi⟩, fun s hs => h s (fun q hq => ?_)⟩
    have eq : y.comp j = MvPolynomial.aeval (s ∘ Subtype.val ∘ x) := by ext; simp [j, i, hs]
    rw [← MvPolynomial.aeval_eq_eval, ← eq]
    exact hy _ (.inr ⟨q, hq, rfl⟩)

theorem manyEmbeddings : ManyEmbeddings K where
  model := model_exists K
  tbasis := tbasis_exists K
  exists_embedding _ := exists_embedding
  onModel _ h := h.onModel

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
