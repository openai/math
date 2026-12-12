module

public import OAI.NumberTheory.Transcendence.Geo.An.Graph
import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.MixedTate.AV.Galois
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# Algebraization of holomorphic maps

Here we deduce `AlgebraizeMap` from `AlgebraizeEmbedding`.
-/

public section
noncomputable section

open AlgebraicGeometry Scheme Hom PSpace CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.Analytic

variable {k ι M : Type} [Field k]

section

open Module MvPolynomial

private lemma expand [Algebra k ℂ] {I : Type} (b : Basis I k ℂ)
    {P : MvPolynomial ι ℂ} {d : ℕ} (hP : P.IsHomogeneous d) :
    ∃ (Q : I → MvPolynomial ι k) (s : Finset I),
      (∀ i, (Q i).IsHomogeneous d) ∧
      P = ∑ i ∈ s, b i • (Q i).map (algebraMap k ℂ) := by
  classical
  let Q (i : I) : MvPolynomial ι k :=
    AddMonoidAlgebra.map (b.coord i).toAddMonoidHom P
  let s := P.support.biUnion (fun m => (b.repr (P.coeff m)).support)
  have hQ (i : I) (m) : (Q i).coeff m = b.repr (P.coeff m) i :=
    coeff_addMonoidAlgebraMap ..
  refine ⟨Q, s, ?_, ?_⟩
  · intro i m hm
    exact hP (fun e => hm (by rw [hQ, e]; simp))
  ext m
  have hs : b.repr (P.coeff m) ∈ Finsupp.supported k k ↑s := by
    by_cases h : P.coeff m = 0
    · simp [h]
    · intro i hi
      exact Finset.mem_biUnion.mpr ⟨m, mem_support_iff.mpr h, hi⟩
  refine (b.linearCombination_repr (P.coeff m)).symm.trans ?_
  rw [Finsupp.linearCombination_apply_of_mem_supported k hs, coeff_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [coeff_smul, coeff_map, hQ, smul_eq_mul, Algebra.smul_def, mul_comm]

lemma CP.descends_of_galois {f : M → CP ι} {σ : k →+* ℂ}
    (hf : ∀ τ : ℂ ≃+* ℂ, τ.toRingHom.comp σ = σ →
      ∀ x, ∃ y, (f x).map τ.toRingHom = f y)
    (d : ℕ) : CP.Descends f σ d := by
  let := σ.toAlgebra
  have : CharZero k := CharZero.of_module ℂ
  intro P hP hv
  let b := Free.chooseBasis k ℂ
  obtain ⟨Q, s, hQ, e⟩ := expand b hP
  rw [e]
  refine Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨Q i, hQ i, ?_, rfl⟩)
  intro x v hm
  refine Fields.coeff_zero_of_galois b.linearIndependent s
    (fun j => ((Q j).map σ).eval v) ?_ i hi
  intro τ
  let t := τ.toRingEquiv.toRingHom
  have ht : t.comp σ = σ := RingHom.ext (τ.commutes)
  obtain ⟨y, hy⟩ := hf τ.toRingEquiv ht x
  have hm' : Rep (f y) (t ∘ v) := by rw [← hy]; exact hm.map t
  rw [← hv y _ hm', e, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_C_mul, map_mul, eval_C, smul_eq_mul, mul_comm]
  congr 1
  change t _ = _
  rw [map_eval, map_map, ht]
  rfl

end

open Set

variable {X Y : Scheme.{0}} {π : X ⟶ Sp k} {ρ : Y ⟶ Sp k} {σ : k →+* ℂ}

/-- A compact embedded complex manifold in a smooth projective ambient
space, stable under Galois action, is cut out by a Zariski closed set. -/
lemma HolEmbedding.exists_closed [AlgebraizeEmbedding]
    [TopologicalSpace M] [Plots M] [CManifold M] [CompactSpace M]
    [hp : IsProjective π] [Smooth π]
    {f : M → π.An (Sp.pt σ)} (hf : HolEmbedding f)
    (he : ∀ τ : ℂ ≃+* ℂ, τ.toRingHom.comp σ = σ →
      ∀ x, ∃ y, (f x).1.map τ.toRingHom = (f y).1) :
    ∃ S : Set X, IsClosed S ∧ range f = π.anSupport (Sp.pt σ) ⁻¹' S := by
  obtain ⟨ι, hi, j, hj⟩ := hp.embedding
  let i := prod.lift π j
  have w : i ≫ prod.fst = π := prod.lift_fst ..
  have hd := CP.descends_of_galois (f := fun x => j.pt (f x).1) (σ := σ)
    (fun τ hτ x => by
      obtain ⟨y, hy⟩ := he τ hτ x
      exact ⟨y, by rw [← pt.pt_map, hy]⟩)
  obtain ⟨Z, p, g, hg, hs, e, _, _, heq⟩ := AlgebraizeEmbedding.exists_scheme σ
    ((j.holEmbedding_of_prod π).comp hf) (Filter.Eventually.of_forall hd).frequently
  let k' := prod.lift p g
  have wk : k' ≫ prod.fst = p := prod.lift_fst ..
  have eq (x : M) : k'.an wk (e x) = i.an w (f x) := by
    apply (anFstHomeomorph _ _).injective
    simp only [anFstHomeomorph_apply, an_val, ← pt.pt_comp, i, k', prod.lift_snd]
    exact heq x
  refine ⟨i ⁻¹' range k', k'.isClosedEmbedding.isClosed_range.preimage i.continuous, ?_⟩
  ext x
  have hiff : i.an w x ∈ range (k'.an wk) ↔ i x.1.support ∈ range k' := by
    rw [range_an_support, ← pt.support_pt]
    rfl
  refine Iff.trans ?_ hiff
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨e y, eq y⟩
  rintro ⟨z, hz⟩
  obtain ⟨y, rfl⟩ := e.surjective z
  rw [eq] at hz
  exact ⟨y, Subtype.ext (i.pt_injective (congrArg Subtype.val hz))⟩

open Graph

private lemma algebraize [AlgebraizeEmbedding]
    [IsProjective π] [Smooth π] [IsProjective ρ] [Smooth ρ]
    (u : π.An (Sp.pt σ) → ρ.An (Sp.pt σ)) (hu : ∀ x, HolAt u x)
    (he : ∀ τ : ℂ ≃+* ℂ, τ.toRingHom.comp σ = σ →
      ∀ x x', x.val.map τ.toRingHom = x'.val → (u x).1.map τ.toRingHom = (u x').1) :
    Algebraizes u := by
  have := IsProjective.isProper π
  have := IsProjective.isProper ρ
  obtain ⟨S, hS, hr⟩ := (holEmbedding_embed u hu).exists_closed (fun τ hτ x => by
    have hx : π.pt (x.1.map τ.toRingHom) = Sp.pt σ := by
      rw [pt.pt_map, x.2, Sp.pt_map, hτ]
    refine ⟨⟨_, hx⟩, (IsPullback.of_hasPullback π ρ).pt_ext ?_ ?_⟩
    · rw [pt.pt_map, fst_embed, fst_embed]
    · rw [pt.pt_map, snd_embed, snd_embed]
      exact he τ hτ _ _ rfl)
  exact algebraizes_of_closed u hS hr

-- As in Geo.Resolution.Main.
lemma smooth_pspace (S : Scheme.{0}) (α : Type) [Finite α] :
    Smooth (prod.fst : S ⨯ PSpace α ⟶ S) := by
  rw [Hom.smooth_iff_forall_smoothAt]
  intro x
  obtain ⟨i, hi⟩ := PSpace.exists_mem_relChart S x
  rw [← PSpace.opensRange_ofAffine] at hi
  obtain ⟨y, rfl⟩ := hi
  apply Hom.SmoothAt.of_open
  rw [PSpace.ofAffine_fst]
  exact Hom.smoothAt _ _

attribute [local instance] smooth_pspace

theorem AlgebraizeMap.assemblyStep [AlgebraizeEmbedding] : AlgebraizeMap where
  exists_morphism {k} _ σ {X Y π ρ} _ _ hq u hu he := by
    obtain ⟨ι, hi, j, hj⟩ := hq.embedding
    let i := prod.lift ρ j
    have w : i ≫ prod.fst = ρ := prod.lift_fst ..
    refine of_post i w (algebraize _ (fun x => (i.regAt_an w _).comp (hu x)) ?_)
    intro τ hτ x y h
    rw [Function.comp_apply, Function.comp_apply, an_val, an_val, ← pt.pt_map, he τ hτ x y h]

end OAI.NumberTheory.Transcendence.Analytic
