module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingBasic
public import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.RingHom.EssFiniteType

/-! # Differential criteria for formal coordinates

Partial coordinates (over a formally smooth map) iff the differentials are
split independent; full charts iff basis. In particular existence of
charts in the essentially finite type smooth local case.
-/

@[expose] public section
noncomputable section

open Function KaehlerDifferential
open scoped TensorProduct

universe u v w

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
  {ι κ : Type*} {f : R →+* A} {z : ι → A}

section Transitivity

namespace Algebra

variable (R S A) [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]

lemma subsingleton_h1Cotangent_iff_injective_mapBaseChange
    [Subsingleton (H1Cotangent R A)] :
    Subsingleton (H1Cotangent S A) ↔ Injective (mapBaseChange R S A) := by
  rw [← LinearMap.ker_eq_bot, (H1Cotangent.exact_δ_mapBaseChange R S A).linearMap_ker_eq,
    LinearMap.range_eq_bot]
  refine ⟨fun _ => Subsingleton.elim .., fun h => subsingleton_of_forall_eq 0 fun x => ?_⟩
  obtain ⟨y, rfl⟩ := (H1Cotangent.exact_map_δ R S A x).mp (by rw [h]; rfl)
  rw [Subsingleton.elim y 0, map_zero]

/-- Formal smoothness of the last map iff cotangent map is split injective,
assuming the composite is formally smooth. -/
lemma formallySmooth_iff_split_mapBaseChange [FormallySmooth R A] :
    FormallySmooth S A ↔
    ∃ l : Ω[A⁄R] →ₗ[A] (A ⊗[S] Ω[S⁄R]), l ∘ₗ mapBaseChange R S A = LinearMap.id := by
  rw [formallySmooth_iff, and_comm,
    subsingleton_h1Cotangent_iff_injective_mapBaseChange R,
    Module.Projective.iff_split_of_projective _ (map_surjective R S A)]
  exact ((exact_mapBaseChange_map R S A).split_tfae'.out 1 2).trans
    (and_iff_right (map_surjective R S A))

lemma formallyUnramified_iff_surjective_mapBaseChange :
    FormallyUnramified S A ↔ Surjective (mapBaseChange R S A) := by
  refine ⟨fun _ x => (exact_mapBaseChange_map R S A x).mp (Subsingleton.elim ..), fun h =>
    ⟨subsingleton_of_forall_eq 0 fun y => ?_⟩⟩
  obtain ⟨x,rfl⟩ := map_surjective R S A y
  exact (exact_mapBaseChange_map R S A x).mpr (h x)

lemma formallyEtale_iff_bijective_mapBaseChange [FormallySmooth R A] :
    FormallyEtale S A ↔ Bijective (mapBaseChange R S A) := by
  rw [FormallyEtale.iff_formallyUnramified_and_formallySmooth,
    formallySmooth_iff_split_mapBaseChange R, formallyUnramified_iff_surjective_mapBaseChange R]
  constructor
  · rintro ⟨surj, l, hl⟩
    exact ⟨(show LeftInverse l _ from LinearMap.congr_fun hl).injective, surj⟩
  · intro h
    exact ⟨h.2, (LinearEquiv.ofBijective _ h).symm.toLinearMap,
      LinearMap.ext (LinearEquiv.ofBijective _ h).symm_apply_apply⟩

end Algebra

end Transitivity

namespace RingHom
open Module

section Algebra

variable [Algebra R A]

private lemma criteria :
    ((algebraMap R A).FormalCoord z ↔ Algebra.FormallySmooth R A ∧
      ∃ l : Ω[A⁄R] →ₗ[A] (ι →₀ A), ∀ i, l (D R A (z i)) = Finsupp.single i 1) ∧
    ((algebraMap R A).UnramCoord z ↔
      Submodule.span A (Set.range (D R A ∘ z)) = ⊤) := by
  let P := MvPolynomial ι R
  let g : P →ₐ[R] A := MvPolynomial.aeval z
  let := g.toAlgebra
  have : IsScalarTower R P A := .of_algebraMap_eq' g.comp_algebraMap.symm
  let b := (mvPolynomialBasis R ι).baseChange A
  have hb (i : ι) : mapBaseChange R P A (b i) = D R A (z i) := by
    rw [Basis.baseChange_apply, mapBaseChange_tmul, one_smul, mvPolynomialBasis_apply, map_D]
    congr 1
    exact MvPolynomial.aeval_X _ _
  refine ⟨⟨fun h => ?_, ?_⟩, ?_⟩
  · have : Algebra.FormallySmooth R A := formallySmooth_algebraMap.mp h.formallySmooth
    obtain ⟨l, hl⟩ := (Algebra.formallySmooth_iff_split_mapBaseChange R P A).mp h
    refine ⟨this, b.repr.toLinearMap ∘ₗ l, fun i => ?_⟩
    rw [← hb, LinearMap.comp_apply, ← LinearMap.comp_apply l, hl]
    exact b.repr_self i
  · rintro ⟨_, l, hl⟩
    apply (Algebra.formallySmooth_iff_split_mapBaseChange R P A).mpr
    refine ⟨b.repr.symm.toLinearMap ∘ₗ l, b.ext fun i => ?_⟩
    simp [hb, hl]
  · refine (Algebra.formallyUnramified_iff_surjective_mapBaseChange R P A).trans ?_
    rw [← show mapBaseChange R P A ∘ b = D R A ∘ z from funext hb,
      Set.range_comp, ← Submodule.map_span, b.span_eq, ← LinearMap.range_eq_map,
      LinearMap.range_eq_top]

lemma formalCoord_iff :
    (algebraMap R A).FormalCoord z ↔ Algebra.FormallySmooth R A ∧
      ∃ l : Ω[A⁄R] →ₗ[A] (ι →₀ A), ∀ i, l (D R A (z i)) = Finsupp.single i 1 :=
  criteria.1

lemma unramCoord_iff :
    (algebraMap R A).UnramCoord z ↔
      Submodule.span A (Set.range (D R A ∘ z)) = ⊤ :=
  criteria.2

lemma FormalCoord.exists_linearMap (h : (algebraMap R A).FormalCoord z)
    {M : Type*} [AddCommMonoid M] [Module A M] (v : ι → M) :
    ∃ l : Ω[A⁄R] →ₗ[A] M, ∀ i, l (D R A (z i)) = v i := by
  obtain ⟨_, l, hl⟩ := formalCoord_iff.mp h
  exact ⟨Finsupp.linearCombination A v ∘ₗ l, by simp [hl]⟩

lemma UnramCoord.linearMap_ext (h : (algebraMap R A).UnramCoord z)
    {M : Type*} [AddCommMonoid M] [Module A M] {l l' : Ω[A⁄R] →ₗ[A] M}
    (e : ∀ i, l (D R A (z i)) = l' (D R A (z i))) : l = l' :=
  LinearMap.ext_on_range (unramCoord_iff.mp h) e

lemma FormalCoord.linearIndependent (h : (algebraMap R A).FormalCoord z) :
    LinearIndependent A (D R A ∘ z) := by
  obtain ⟨l, hl⟩ := h.exists_linearMap (Finsupp.basisSingleOne (R := A))
  exact .of_comp l (by
    rw [show l ∘ D R A ∘ z = _ from funext hl]
    exact Basis.linearIndependent _)

lemma FormalCoord.linearIndependent_baseChange (h : (algebraMap R A).FormalCoord z)
    (S : Type*) [CommRing S] [Algebra A S] :
    LinearIndependent S (TensorProduct.mk A S Ω[A⁄R] 1 ∘ D R A ∘ z) := by
  obtain ⟨l, hl⟩ := h.exists_linearMap (Finsupp.basisSingleOne (R := S))
  refine .of_comp (l.liftBaseChange S) ?_
  convert Finsupp.basisSingleOne.linearIndependent (R := S) (ι := ι) using 1
  ext i : 1
  simp [hl]

def FormalChart.basis (h : (algebraMap R A).FormalChart z) :
    Basis ι A Ω[A⁄R] :=
  .mk h.formalCoord.linearIndependent (unramCoord_iff.mp h.unramCoord).ge

lemma FormalChart.basis_apply (h : (algebraMap R A).FormalChart z) (i : ι) :
    h.basis i = D R A (z i) := by
  simp [basis]

lemma FormalChart.of_basis (hf : Algebra.FormallySmooth R A)
    (b : Basis ι A Ω[A⁄R]) (hb : ∀ i, b i = D R A (z i)) :
    (algebraMap R A).FormalChart z := by
  rw [formalChart_iff, formalCoord_iff, unramCoord_iff,
    ← show ⇑b = D R A ∘ z from funext hb]
  exact ⟨⟨hf, b.repr.toLinearMap, by simp [← hb]⟩, b.span_eq⟩

end Algebra

lemma rdim_algebraMap (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    (algebraMap R A).rdim = finrank A Ω[A⁄R] := by
  exact congrArg (fun (_ : Algebra R A) => finrank A Ω[A⁄R]) toAlgebra_algebraMap

section

variable [Nontrivial A]

lemma FormalChart.rdim_eq (h : f.FormalChart z) : f.rdim = Nat.card ι := by
  let := f.toAlgebra
  exact finrank_eq_nat_card_basis (FormalChart.basis (R := R) h)

lemma FormalCoord.injective (h : f.FormalCoord z) : Injective z := by
  let := f.toAlgebra
  exact (FormalCoord.linearIndependent (R := R) h).injective.of_comp

lemma FormalCoord.finite (h : f.FormalCoord z) (ft : f.EssFiniteType) :
    _root_.Finite ι := by
  let := f.toAlgebra
  have : Algebra.EssFiniteType R A := ft
  exact (FormalCoord.linearIndependent (R := R) h).finite

lemma FormalCoord.card_le (h : f.FormalCoord z) (ft : f.EssFiniteType) :
    Nat.card ι ≤ f.rdim := by
  let := f.toAlgebra
  have : Algebra.EssFiniteType R A := ft
  have := h.finite ft
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card]
  exact (FormalCoord.linearIndependent (R := R) h).fintype_card_le_finrank

end

lemma unramCoord_id (f : R →+* A) : f.UnramCoord (@_root_.id A) :=
  UnramCoord.of_ext fun _ _ _ _ _ _ _ _ _ he => RingHom.ext he

section Local

variable [IsLocalRing A]

lemma UnramCoord.exists_chart (h : f.UnramCoord z) (hf : f.FormallySmooth)
    (ft : f.EssFiniteType) :
    ∃ a : Fin f.rdim → ι, f.FormalChart (z ∘ a) := by
  let := f.toAlgebra
  have : Algebra.FormallySmooth R A := hf
  have : Algebra.EssFiniteType R A := ft
  obtain ⟨κ, a, b, hb⟩ := exists_basis_of_span_of_flat (D R A ∘ z) (unramCoord_iff.mp h)
  have hc : f.FormalChart (z ∘ a) := FormalChart.of_basis ‹_› b hb
  have := hc.formalCoord.finite ft
  rw [hc.rdim_eq]
  exact ⟨a ∘ (Finite.equivFin κ).symm, hc.reindex (Finite.equivFin κ).symm⟩

lemma FormallySmooth.exists_chart (h : f.FormallySmooth) (ft : f.EssFiniteType) :
    ∃ z : Fin f.rdim → A, f.FormalChart z :=
  (unramCoord_id f).exists_chart h ft

lemma UnramCoord.chart (h : f.UnramCoord z) (hf : f.FormallySmooth)
    (ft : f.EssFiniteType) [_root_.Finite ι] (le : Nat.card ι ≤ f.rdim) :
    f.FormalChart z := by
  obtain ⟨a, ha⟩ := h.exists_chart hf ft
  have inj := ha.formalCoord.injective.of_comp
  have eq := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_fin] at eq
  let e := Equiv.ofBijective a ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨inj, (Nat.card_fin _).trans (le_antisymm eq le)⟩)
  convert (show f.FormalChart (z ∘ e) from ha).reindex e.symm using 1
  ext
  simp

lemma FormalCoord.exists_chart_of_unramCoord (h : f.FormalCoord z) (ft : f.EssFiniteType)
    {t : κ → A} (ht : f.UnramCoord (Sum.elim z t)) :
    ∃ a : Fin (f.rdim - Nat.card ι) → κ, f.FormalChart (Sum.elim z (t ∘ a)) := by
  let p := algebraMap R (MvPolynomial ι R)
  let g := MvPolynomial.eval₂Hom f z
  have ge : g.comp p = f := RingHom.ext (MvPolynomial.eval₂Hom_C _ _)
  have gz : g ∘ MvPolynomial.X = z := funext (MvPolynomial.eval₂Hom_X' _ _)
  have gt : g.UnramCoord t :=
    .of_comp (f := p) (z := MvPolynomial.X) (by rw [ge, gz]; exact ht)
  obtain ⟨a, ha⟩ := gt.exists_chart h (.of_comp p (by rwa [ge]))
  have hp : p.FormalChart MvPolynomial.X := formalChart_X _ _
  have hc := hp.comp ha
  rw [ge, gz] at hc
  have := h.finite ft
  rw [hc.rdim_eq, Nat.card_sum, Nat.card_fin, Nat.add_sub_cancel_left]
  exact ⟨a, hc⟩

lemma FormalCoord.exists_chart (h : f.FormalCoord z) (ft : f.EssFiniteType) :
    ∃ t : Fin (f.rdim - Nat.card ι) → A, f.FormalChart (Sum.elim z t) :=
  h.exists_chart_of_unramCoord ft (t := _root_.id)
    ((unramCoord_id f).mono fun a _ => ⟨.inr a, rfl⟩)

lemma FormalCoord.chart (h : f.FormalCoord z) (ft : f.EssFiniteType)
    (le : f.rdim ≤ Nat.card ι) : f.FormalChart z := by
  obtain ⟨t, ht⟩ := h.exists_chart ft
  refine formalChart_iff.mpr ⟨h, ht.unramCoord.mono ?_⟩
  rintro _ ⟨(i|j), rfl⟩
  · exact ⟨i, rfl⟩
  · exact False.elim (by have := j.isLt; omega)

open IsLocalRing
local notation "k" => ResidueField A

lemma FormalCoord.of_linearIndependent [Algebra R A] [Algebra.EssFiniteType R A]
    (hf : Algebra.FormallySmooth R A)
    (li : LinearIndependent k (TensorProduct.mk A k Ω[A⁄R] 1 ∘ D R A ∘ z)) :
    (algebraMap R A).FormalCoord z := by
  have := li.finite
  have : Free A Ω[A⁄R] := free_of_flat_of_isLocalRing
  let p := Finsupp.linearCombination A (D R A ∘ z)
  let b := (Finsupp.basisSingleOne (R := A) (ι := ι)).baseChange k
  have he : (p.baseChange k).comp b.repr.symm.toLinearMap =
      Finsupp.linearCombination k (TensorProduct.mk A k Ω[A⁄R] 1 ∘ D R A ∘ z) := by
    ext i
    simp [b, p]
  have hi : Injective (p.baseChange k) := by
    rw [linearIndependent_iff_injective_finsuppLinearCombination, ← he] at li
    intro x y h
    obtain ⟨x,rfl⟩ := b.repr.symm.surjective x
    obtain ⟨y,rfl⟩ := b.repr.symm.surjective y
    exact congrArg _ (li h)
  obtain ⟨l, hl⟩ := (split_injective_iff_lTensor_residueField_injective p).mpr hi
  rw [formalCoord_iff]
  refine ⟨hf, l, fun i => ?_⟩
  simpa [p] using LinearMap.congr_fun hl (Finsupp.single i 1)

variable [Algebra R A] [Algebra.EssFiniteType R A]
    {K : Type*} [Field K] [Algebra A K] [IsLocalHom (algebraMap A K)]

/-- Test independence by individual dual vectors over any residue extension. -/
lemma FormalCoord.of_dual [DecidableEq ι] (hf : Algebra.FormallySmooth R A)
    (h : ∀ i, ∃ l : Ω[A⁄R] →ₗ[A] K, ∀ j, l (D R A (z j)) = if j = i then 1 else 0) :
    (algebraMap R A).FormalCoord z := by
  let := (ResidueField.lift (algebraMap A K)).toAlgebra
  have : IsScalarTower A k K := .of_algebraMap_eq fun _ => rfl
  apply of_linearIndependent hf
  rw [linearIndependent_iff']
  intro t w e i hi
  obtain ⟨l, hl⟩ := h i
  apply (algebraMap k K).injective
  simpa [hl, ite_smul, smul_ite, Algebra.smul_def, hi] using congrArg (l.liftBaseChange k) e

lemma FormalCoord.of_linearMap [IsLocalRing S] [Algebra A S] [IsLocalHom (algebraMap A S)]
    (hf : Algebra.FormallySmooth R A)
    (h : ∀ v : ι → S, ∃ l : Ω[A⁄R] →ₗ[A] S, ∀ i, l (D R A (z i)) = v i) :
    (algebraMap R A).FormalCoord z := by
  classical
  have : IsLocalHom (algebraMap A (ResidueField S)) := by
    rw [IsScalarTower.algebraMap_eq A S]
    change IsLocalHom ((residue S).comp _)
    infer_instance
  refine of_dual (K := ResidueField S) hf fun i => ?_
  obtain ⟨l, hl⟩ := h (fun j => if j = i then 1 else 0)
  exact ⟨(IsScalarTower.toAlgHom A S (ResidueField S)).toLinearMap.comp l,
    fun j => by simp [hl, apply_ite]⟩

/-- Nakayama in dual form. -/
lemma _root_.IsLocalRing.span_eq_top_of_dual_field {M : Type*}
    [AddCommGroup M] [Module A M] [Module.Finite A M] {v : ι → M}
    (h : ∀ l : M →ₗ[A] K, (∀ i, l (v i) = 0) → l = 0) :
    Submodule.span A (Set.range v) = ⊤ := by
  let N := Submodule.span A (Set.range v)
  rw [← Submodule.Quotient.subsingleton_iff, ← subsingleton_tensorProduct (R := A)]
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨x, rfl⟩ := ((TensorProduct.mk_surjective A (M ⧸ N) k
    Ideal.Quotient.mk_surjective).comp N.mkQ_surjective) x
  let b := Free.chooseBasis k (k ⊗[A] (M ⧸ N))
  apply b.repr.injective
  ext j
  let e : k →ₐ[A] K := ⟨ResidueField.lift (algebraMap A K), fun _ => rfl⟩
  have he := h (e.toLinearMap ∘ₗ ((b.coord j).restrictScalars A) ∘ₗ
    TensorProduct.mk A k _ 1 ∘ₗ N.mkQ) (fun i => by
      have : N.mkQ (v i) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr
        (Submodule.subset_span ⟨i, rfl⟩)
      simp only [LinearMap.comp_apply, this, map_zero])
  rw [map_zero, Finsupp.zero_apply]
  apply e.injective
  rw [map_zero]
  exact LinearMap.congr_fun he x

lemma UnramCoord.of_linearMap
    (h : ∀ l : Ω[A⁄R] →ₗ[A] K, (∀ i, l (D R A (z i)) = 0) → l = 0) :
    (algebraMap R A).UnramCoord z :=
  unramCoord_iff.mpr (span_eq_top_of_dual_field (v := D R A ∘ z) h)

end Local

end RingHom
