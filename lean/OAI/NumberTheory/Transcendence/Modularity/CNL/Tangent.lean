module

import Mathlib.LinearAlgebra.Dual.Lemmas

public import OAI.NumberTheory.Transcendence.Modularity.CNL.PS
public import Mathlib.RingTheory.DualNumber
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.Tactic.Ring

/-!
# Presentations and relative tangent counts for CNL algebras

A relative tangent vector at the base residue field is a map into dual numbers,
lying over augmentation on the smaller algebra. The number of such vectors gives
a sharp bound for the number of variables needed in a relative power series presentation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

open Function IsLocalRing MvPowerSeries
open scoped MvPowerSeries.WithPiTopology DualNumber

variable {O : Type} [CommRing O] {R S : CNL O}

lemma Strict.surjective_of_maximalIdeal_le (h : S.Strict) (f : R →ₐ[O] S)
    (hf : maximalIdeal S ≤ (maximalIdeal R).map f) :
    Surjective f := by
  have : IsHausdorff ((maximalIdeal R).map f.toRingHom) S := by
    rw [show (maximalIdeal R).map f.toRingHom = maximalIdeal S from le_antisymm (Ideal.map_le_iff_le_comap.mpr
      fun x hx ↦ CNL.map_mem f hx) hf]
    infer_instance
  refine surjective_of_mk_map_comp_surjective (I := maximalIdeal R) f.toRingHom ?_
  refine Ideal.Quotient.mk_surjective.forall.mpr fun y ↦ ?_
  obtain ⟨a, ha⟩ := h y
  rw [← f.commutes] at ha
  exact ⟨_, (Ideal.Quotient.eq.mpr (hf ha)).symm⟩

lemma exists_generators {A M σ : Type*} [Semiring A] [AddCommMonoid M] [Module A M]
    {p : Submodule A M} (hp : p.FG) [Finite σ] (h : p.spanFinrank ≤ Nat.card σ) :
    ∃ x : σ → M, (∀ i, x i ∈ p) ∧ Submodule.span A (Set.range x) = p := by
  obtain ⟨s, hs, he⟩ := hp.exists_span_finset_card_eq_spanFinrank
  let := Fintype.ofFinite σ
  obtain ⟨e⟩ : Nonempty (s ↪ σ) := Embedding.nonempty_of_card_le (by
    simpa [hs, Nat.card_eq_fintype_card] using h)
  let y : s → p := fun a ↦ ⟨a, he ▸ Submodule.subset_span a.property⟩
  let x := extend e y (fun _ ↦ (0 : p))
  refine ⟨fun i ↦ x i, fun i ↦ (x i).property, le_antisymm
    (Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun i ↦ (x i).property)
    (he.ge.trans <| Submodule.span_mono fun a ha ↦ ?_)⟩
  exact ⟨e ⟨a, ha⟩, congrArg Subtype.val (e.injective.extend_apply y _ _)⟩

/-- Relative power series presentation if the maximal ideal on the relative
special fiber needs few generators. More generally, allow a surjection on the
target controlled by the image of the source maximal ideal. -/
theorem Strict.relative_presentation {B : CNL O}
    (h : S.Strict) (f : R →ₐ[O] S) (q : S →ₐ[O] B) (hq : Surjective q)
    (hk : RingHom.ker q ≤ (maximalIdeal R).map f) (σ : Type) [Finite σ]
    (hd : (maximalIdeal B).spanFinrank ≤ Nat.card σ) :
    ∃ g : MvPowerSeries σ R →ₐ[O] S, (∀ x, g (C x) = f x) ∧ Surjective g := by
  obtain ⟨y, hy, he⟩ := exists_generators (IsNoetherian.noetherian _) hd
  choose x hx using fun i ↦ hq (y i)
  have hm (i) : x i ∈ maximalIdeal S := fun hu ↦ hy i ((hx i) ▸ hu.map q)
  obtain ⟨g, hg, hgx⟩ := exists_evalPS f x hm
  refine ⟨g, hg, h.surjective_of_maximalIdeal_le (R := R.ps σ) g ?_⟩
  let J := (maximalIdeal (MvPowerSeries σ R)).map g
  have hJ : (maximalIdeal R).map f ≤ J := by
    refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
    rw [Ideal.mem_comap, ← hg]
    exact Ideal.mem_map_of_mem _ (CNL.map_mem C ha)
  change maximalIdeal S ≤ J
  rw [show J = J ⊔ RingHom.ker q from (sup_eq_left.mpr (hk.trans hJ)).symm,
    ← Ideal.comap_map_of_surjective' q hq]
  have hy' : maximalIdeal B ≤ J.map q := by
    rw [← he]
    refine Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_)
    rw [← hx, ← hgx]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (X_mem i))
  exact fun _ ha ↦ hy' (CNL.map_mem q ha)

variable [IsLocalRing O]

/-- Any strict CNL algebra over a compact Hausdorff Noetherian local ring is
a quotient of a formal power series algebra. -/
theorem Strict.presentation [IsNoetherianRing O] [TopologicalSpace O]
    [IsTopologicalRing O] [CompactSpace O] [T2Space O] (h : S.Strict) :
    ∃ (n : ℕ) (f : MvPowerSeries (Fin n) O →ₐ[O] S), Surjective f := by
  obtain ⟨f, -, hf⟩ := h.relative_presentation (R := base O) (B := S) (Algebra.ofId O S)
    (AlgHom.id O S) surjective_id
    (fun x hx ↦ (show x = 0 from hx) ▸ Ideal.zero_mem _)
    (Fin (maximalIdeal S).spanFinrank) (by simp)
  exact ⟨_, f, hf⟩

/-- The relative tangent set. -/
abbrev relativeTangent (f : R →ₐ[O] S) (hR : R.Strict) :=
  {g : S →ₐ[O] DualNumber (ResidueField O) //
    ∀ x, g (f x) = algebraMap _ _ (hR.aug x)}

omit [IsLocalRing O] in
lemma finite_algHom (S : CNL O) (A : Type*) [CommRing A] [IsLocalRing A]
    [Algebra O A] [Finite A] : Finite (S →ₐ[O] A) := by
  have : Finite (ResidueField A) := Finite.of_surjective _ residue_surjective
  obtain ⟨n, hn⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal A).mp inferInstance
  let g (f : S →ₐ[O] A) := Ideal.Quotient.liftₐ (maximalIdeal S ^ n) f fun x hx ↦ hn.le (map_mem_pow f hx)
  exact Finite.of_injective (fun f ↦ ⇑(g f)) fun _ _ h ↦
    AlgHom.ext fun x ↦ congrFun h (Ideal.Quotient.mk _ x)

scoped instance dualNumber_finite (K : Type*) [Finite K] :
    Finite (DualNumber K) :=
  inferInstanceAs (Finite (K × K))

scoped instance finite_dualAlgHom [Finite (ResidueField O)] :
    Finite (S →ₐ[O] DualNumber (ResidueField O)) := finite_algHom ..

/-! ### Injecting cotangent functionals into the tangent set -/

section

variable {B : CNL O} (h : B.Strict) (h0 : ∀ a ∈ maximalIdeal O, algebraMap O B a = 0)

open TrivSqZeroExt

include h0 in
private lemma exists_dual (g : Module.Dual (ResidueField B) (CotangentSpace B)) :
    ∃ F : B →ₐ[O] DualNumber (ResidueField O), ∀ x : maximalIdeal B,
      snd (F x) = h.residueEquiv.symm (g ((maximalIdeal B).toCotangent x)) := by
  let i : ResidueField O →ₐ[O] B := Ideal.Quotient.liftₐ _ (Algebra.ofId O B) h0
  let σ := i.comp h.aug
  have hd (x : B) : x - σ x ∈ maximalIdeal B :=
    (h.aug_eq_zero _).mp (by rw [map_sub, h.aug_unique (h.aug.comp σ) x]; exact sub_self _)
  let d (x : B) : maximalIdeal B := ⟨_, hd x⟩
  let L := h.residueEquiv.symm.toRingEquiv.toAddEquiv.toAddMonoidHom.comp
    ((g.restrictScalars B).comp (maximalIdeal B).toCotangent).toAddMonoidHom
  have hL (r : B) x : L (r • x) = h.aug r * L x := by
    simp [L, show h.aug r = h.residueEquiv.symm (residue B r) from rfl, Algebra.smul_def]
  let F : B →ₐ[O] DualNumber (ResidueField O) := {
    toFun x := ⟨h.aug x, L (d x)⟩
    map_zero' := by ext <;> simp [d]; exact map_zero L
    map_one' := by ext <;> simp [d]; exact map_zero L
    map_add' x y := by
      have : d (x + y) = d x + d y := Subtype.ext (by simp [d]; ring)
      ext
      · exact map_add h.aug x y
      · change L (d (x + y)) = L (d x) + L (d y)
        rw [this, map_add]
    map_mul' x y := by
      have : d (x * y) = x • d y + σ y • d x := Subtype.ext (by simp [d]; ring)
      have he : h.aug (σ y) = h.aug y := (h.aug_unique (h.aug.comp σ) y).symm
      ext
      · exact map_mul h.aug x y
      · change L (d (x * y)) = h.aug x * L (d y) + L (d x) * h.aug y
        rw [this, map_add, hL, hL, he, mul_comm (h.aug y)]
    commutes' a := by
      ext <;> simp [d]
      · rfl
      · exact map_zero L
  }
  refine ⟨F, fun x ↦ ?_⟩
  have : d x = x := Subtype.ext (by simp [d, σ, (h.aug_eq_zero _).mpr x.property])
  exact congrArg L this

include h in
lemma bound_relativeTangent (hR : R.Strict) (f : R →ₐ[O] S) (q : S →ₐ[O] B)
    (hq : Surjective q) (hk : ∀ x ∈ maximalIdeal R, q (f x) = 0) :
    Nat.card (ResidueField O) ^ (maximalIdeal B).spanFinrank ≤
      Nat.card (relativeTangent f hR) := by
  have : Finite (ResidueField O) := Finite.of_injective _ h.residueEquiv.injective
  have h0 (a) (ha : a ∈ maximalIdeal O) : algebraMap O B a = 0 := by
    rw [← q.commutes, ← f.commutes]
    exact hk _ (CNL.map_mem _ ha)
  choose F hF using exists_dual h h0
  let G (g) : relativeTangent f hR := ⟨(F g).comp q, fun x ↦ by
    obtain ⟨a, ha⟩ := hR x
    have e1 := hk _ ha
    have e2 := (hR.aug_eq_zero _).mpr ha
    simp only [map_sub, AlgHom.commutes, sub_eq_zero] at e1 e2
    rw [AlgHom.comp_apply, e1, e2, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]⟩
  rw [Nat.card_congr h.residueEquiv.toEquiv,
    spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, ← Subspace.dual_finrank_eq,
    ← Module.natCard_eq_pow_finrank]
  refine Nat.card_le_card_of_injective G fun g₁ g₂ he ↦ LinearMap.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := (maximalIdeal B).toCotangent_surjective y
  apply h.residueEquiv.symm.injective
  rw [← hF, ← hF]
  obtain ⟨z, hz⟩ := hq x
  rw [← hz]
  exact congrArg (fun a ↦ snd (a.val z)) he

end

/-- Few relative tangent vectors suffice to bound the number of relative generators. -/
theorem Strict.presentation_of_tangent (h : S.Strict) (f : R →ₐ[O] S) (hR : R.Strict)
    (σ : Type) [Finite σ]
    (hd : Nat.card (relativeTangent f hR) ≤ Nat.card (ResidueField O) ^ Nat.card σ) :
    ∃ g : MvPowerSeries σ R →ₐ[O] S, (∀ x, g (C x) = f x) ∧ Surjective g := by
  let I := (maximalIdeal R).map f
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top Ideal.IsPrime.ne_top' <|
    show I ≤ maximalIdeal S from Ideal.map_le_iff_le_comap.mpr fun x hx ↦ CNL.map_mem f hx
  let q : S →ₐ[O] S.quotient I hI := Ideal.Quotient.mkₐ O I
  have hq : Surjective q := Ideal.Quotient.mkₐ_surjective O I
  have : Finite (ResidueField O) := Finite.of_injective _ h.residueEquiv.injective
  refine h.relative_presentation f q hq (fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp hx) _
    ((pow_right_strictMono₀ (a := Nat.card (ResidueField O)) Finite.one_lt_card).le_iff_le.mp ?_)
  exact (bound_relativeTangent (h.of_surjective q hq) hR f q hq (fun _ hx ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx))).trans hd

end OAI.NumberTheory.Transcendence.Modularity.CNL
