module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Locus
import all OAI.RingTheory.HenselianPair.Lifting
import Mathlib.Order.Filter.AtTopBot.Finite

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.QuantitativeShift

variable {B : Type} [CommRing B]

@[expose] public section

/-- A Henselian property stated as fixed point existence. -/
def Solves (A : Subring B) (τ : B) : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ι → ℕ) (c : ι → B), (∀ i, c i ∈ A) →
    ∃ z ∈ A, z = 1 + τ * ∑ i, c i * z ^ d i

variable {F I : Type} [Field F]

/-- Finite denominator test allowing controlled perturbation on S.
The coordinate ring R also belongs to the test; inside F,
`S ⊆ D` and D generates R as a k-algebra. -/
structure Test (k : Type) [Field k] [Algebra k F] (t : I → F) (S : Finset F) where
  R : Subalgebra k F
  D : Finset F
  generates : Algebra.adjoin k (D : Set F) = R
  covers : S ⊆ D
  coord : I → R
  val_coord : ∀ i, (coord i : F) = t i
  shift {B : Type} [CommRing B] (A : Subring B) (τ b : B) (δ : I → B) (φ : R →+* B) :
    τ ∈ A → b ∈ A → (∀ i, δ i ∈ A) → Solves A τ → Solves ⊤ τ →
    (∀ x : R, (x : F) ∈ D → b * φ x ∈ A) →
    ∃ ψ : R →+* B,
      (∀ c : k, ψ (algebraMap k R c) = φ (algebraMap k R c)) ∧
      (∀ i, ψ (coord i) = φ (coord i) + τ * b^2 * δ i) ∧
      (∀ x : R, (x : F) ∈ S → ∃ a ∈ A, ψ x = φ x + τ * b * a)

end -- public section

/-! ## A smooth ring in the target field -/

section SmoothModel

open Algebra
variable {R F : Type} [CommRing R] [IsDomain R] [CharZero R] [IsNoetherianRing R]
  [Field F] [Algebra R F]

private lemma away (R A : Type) [CommRing R] [IsDomain R] [CharZero R] [IsNoetherianRing R]
    [CommRing A] [IsDomain A] [Algebra R A] [FiniteType R A] [FaithfulSMul R A] :
    ∃ f : A, f ≠ 0 ∧ Smooth R (Localization.Away f) := by
  have : FinitePresentation R A := FinitePresentation.of_finiteType.mp inferInstance
  have : IsSmoothAt R (⊥ : Ideal A) := by
    unfold IsSmoothAt Localization.AtPrime
    rw [Ideal.primeCompl_bot]
    have := EssFiniteType.comp R A (FractionRing A)
    let := FractionRing.liftAlgebra R (FractionRing A)
    have := EssFiniteType.of_comp R (FractionRing R) (FractionRing A)
    have : FormallySmooth (FractionRing R) (FractionRing A) := .of_perfectField
    have : FormallySmooth R (FractionRing R) := .of_isLocalization (nonZeroDivisors R)
    exact FormallySmooth.comp R (FractionRing R) (FractionRing A)
  exact IsSmoothAt.exists_notMem_smooth R (⊥ : Ideal A)

private lemma smooth_ring (hinj : Function.Injective (algebraMap R F)) (S : Finset F) :
    ∃ T : Subalgebra R F, (S : Set F) ⊆ T ∧ Smooth R T := by
  let A := adjoin R (S : Set F)
  have : FiniteType R A := A.fg_iff_finiteType.mp ⟨S, rfl⟩
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective ..).mpr fun _ _ e =>
    hinj (congrArg A.val e)
  obtain ⟨f, hf, sm⟩ := away R A
  have h (y : Submonoid.powers f) : IsUnit (A.val y) := by
    obtain ⟨_, n, rfl⟩ := y
    exact isUnit_iff_ne_zero.mpr fun e => pow_ne_zero n hf (Subtype.ext e)
  let g : Localization.Away f →ₐ[R] F := IsLocalization.liftAlgHom h
  have hg (x : A) : g (algebraMap A _ x) = A.val x := IsLocalization.lift_eq h x
  have inj : Function.Injective g := (IsLocalization.lift_injective_iff h).mpr fun x y =>
    ⟨fun e => (hg x).symm.trans ((congrArg g e).trans (hg y)), fun e => congrArg _ (Subtype.ext e)⟩
  exact ⟨g.range, fun _ hx => ⟨_, hg ⟨_, subset_adjoin hx⟩⟩,
    Smooth.of_equiv (AlgEquiv.ofInjective g inj)⟩

end SmoothModel

/-! ## The solvability property -/

variable {A : Subring B} {τ : B}

private lemma Solves.unit (h : Solves A τ) {a : B} (ha : a ∈ A) :
    ∃ z ∈ A, (1 + τ * a) * z = 1 := by
  obtain ⟨z, hz, eq⟩ := h Unit (fun _ => 1) (fun _ => -a) (fun _ => neg_mem ha)
  simp only [Fintype.sum_unique, pow_one] at eq
  exact ⟨z, hz, by linear_combination eq⟩

open Polynomial in
private lemma Solves.poly (h : Solves A τ) (ht : τ ∈ A) (p : Polynomial A) :
    ∃ z, z = 1 + (⟨τ, ht⟩ : A) * p.eval z := by
  obtain ⟨z, hz, eq⟩ := h p.support Subtype.val (fun i => p.coeff i) (fun _ => Subtype.prop _)
  refine ⟨⟨z, hz⟩, (show Function.Injective A.subtype from Subtype.val_injective) ?_⟩
  change z = A.subtype _
  rw [eval_eq_sum, Polynomial.sum, ← Finset.sum_attach, map_add, map_mul, map_sum]
  exact eq

open Polynomial in
private lemma Solves.hen (t : A) (h : Solves A t) :
    HenselianRing A (Ideal.span ({t} : Set A)) := by
  apply OAI.RingTheory.HenselianPair.of_fixed
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_jacobson_bot]
    intro y
    obtain ⟨z, hz, eq⟩ := h.unit y.property
    rw [add_comm, isUnit_iff_exists_inv]
    exact ⟨⟨z, hz⟩, Subtype.ext eq⟩
  intro c hc q
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hc
  obtain ⟨z, eq⟩ := h.poly t.property (C a * X^2 * q.comp (C (t * a) * X))
  rw [eval_mul, eval_mul, eval_C, eval_pow, eval_X, eval_comp, eval_mul, eval_C, eval_X,
    Subtype.coe_eta] at eq
  refine ⟨t * a * z, Ideal.mul_mem_right _ _ hc, ?_⟩
  linear_combination t * a * eq

-- We may enlarge A if we shrink τ by the same factor that clears
-- denominators for the larger ring.
private lemma Solves.enlarge (h : Solves A τ) (C : Subring B) (hC : A ≤ C)
    (b : B) (hb : ∀ x ∈ C, b * x ∈ A) : Solves C (τ * b) := by
  intro ι _ d c hc
  obtain ⟨z, hz, eq⟩ := h ι d (fun i => b * c i) (fun i => hb _ (hc i))
  refine ⟨z, hC hz, ?_⟩
  rw [mul_assoc, Finset.mul_sum]
  simpa only [mul_assoc] using eq

-- Restricted product.
open Filter

section Restricted

variable {ι : Type} (l : Filter ι)
variable {D : ι → Type} [∀ i, CommRing (D i)] (A : ∀ i, Subring (D i))

private def restricted : Subring (∀ i, D i) where
  carrier := {x | ∀ᶠ i in l, x i ∈ A i}
  zero_mem' := .of_forall fun _ => zero_mem _
  one_mem' := .of_forall fun _ => one_mem _
  add_mem' hx hy := (hx.and hy).mono fun _ h => add_mem h.1 h.2
  mul_mem' hx hy := (hx.and hy).mono fun _ h => mul_mem h.1 h.2
  neg_mem' hx := hx.mono fun _ => neg_mem

private lemma solves_restricted (t : ∀ i, D i) (h : ∀ i, Solves (A i) (t i))
    (h' : ∀ i, Solves ⊤ (t i)) : Solves (restricted l A) t := by
  intro σ _ d c hc
  let good (i : ι) := ∀ j, c j i ∈ A i
  have ex (i : ι) :
      ∃ z, (good i → z ∈ A i) ∧ z = 1 + t i * ∑ j, c j i * z ^ d j := by
    by_cases hi : good i
    · obtain ⟨z, hz, eq⟩ := h i σ d _ hi
      exact ⟨z, fun _ => hz, eq⟩
    obtain ⟨z, -, eq⟩ := h' i σ d (fun j => c j i) (fun _ => trivial)
    exact ⟨z, (hi · |>.elim), eq⟩
  choose z hz eq using ex
  have e : ∀ᶠ i in l, good i := eventually_all.mpr hc
  refine ⟨z, e.mono hz, funext fun i => ?_⟩
  simp only [Pi.add_apply, Pi.one_apply, Pi.mul_apply, Finset.sum_apply, Pi.pow_apply]
  exact eq i

end Restricted

-- The easy enlargement trick: clearing the image of φ clears all
-- the subring generated over A.
private lemma clears {R : Type} [CommRing R] (φ : R →+* B) (b : B)
    (h : ∀ x, b * φ x ∈ A) :
    ∃ C : Subring B, A ≤ C ∧ (∀ x, φ x ∈ C) ∧ ∀ x ∈ C, b * x ∈ A := by
  let C := Algebra.adjoin A (Set.range φ)
  refine ⟨C.toSubring, fun x hx => C.algebraMap_mem ⟨_, hx⟩,
    fun x => Algebra.subset_adjoin (Set.mem_range_self _), fun x hx => ?_⟩
  change x ∈ (Algebra.adjoin A _).toSubmodule at hx
  rw [Algebra.adjoin_eq_span] at hx
  induction hx using Submodule.span_induction with
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ ih jh => rw [mul_add]; exact add_mem ih jh
  | smul a x _ ih => rw [mul_smul_comm]; exact mul_mem a.property ih
  | mem x hx =>
    obtain ⟨y, rfl⟩ : x ∈ φ.range :=
      (Submonoid.closure_le.mpr (show Set.range φ ⊆ φ.range.toSubmonoid from le_rfl)) hx
    exact h y

/-! ## From denominator control everywhere to finite tests -/

variable {k R I : Type} [Field k] [CommRing R] [Algebra k R]

-- `Payload` bundles parameters for the shifting operation.
private structure Payload (R I : Type) [CommRing R] where
  B : Type
  [inst : CommRing B]
  A : Subring B
  τ : B
  b : B
  δ : I → B
  φ : R →+* B
  hτ : τ ∈ A
  hb : b ∈ A
  hδ : ∀ i, δ i ∈ A
  solve : Solves A τ

attribute [local instance] Payload.inst

private def Payload.Moves (P : Payload R I) (k : Type) [Field k] [Algebra k R]
    (t : I → R) (S : Set R) : Prop :=
  ∃ ψ : R →+* P.B,
    (∀ c : k, ψ (algebraMap k R c) = P.φ (algebraMap k R c)) ∧
    (∀ i, ψ (t i) = P.φ (t i) + P.τ * P.b^2 * P.δ i) ∧
    (∀ x ∈ S, ∃ a ∈ P.A, ψ x = P.φ x + P.τ * P.b * a)

private lemma compact (t : I → R) {S : Set R} (hS : S.Finite)
    (h : ∀ P : Payload R I, (∀ x, P.b * P.φ x ∈ P.A) → P.Moves k t Set.univ) :
    ∃ D : Finset R, ∀ P : Payload R I, Solves ⊤ P.τ →
      (∀ x ∈ D, P.b * P.φ x ∈ P.A) → P.Moves k t S := by
  classical
  by_contra! hc
  choose P solve clear bad using hc
  let Q : Payload R I :=
    { B := ∀ D, (P D).B
      A := restricted atTop (fun D => (P D).A)
      τ := fun D => (P D).τ
      b := fun D => (P D).b
      δ := fun i D => (P D).δ i
      φ := RingHom.pi fun D => (P D).φ
      hτ := .of_forall fun D => (P D).hτ
      hb := .of_forall fun D => (P D).hb
      hδ := fun i => .of_forall fun D => (P D).hδ i
      solve := solves_restricted _ _ _ (fun D => (P D).solve) solve }
  have hclear (x : R) : Q.b * Q.φ x ∈ Q.A :=
    (eventually_ge_atTop ({x} : Finset R)).mono fun D hD => clear D x (hD (by simp))
  obtain ⟨ψ, scal, coord, close⟩ := h Q hclear
  choose a ha eq using fun x => close x (Set.mem_univ _)
  have : ∀ᶠ D in atTop, ∀ x ∈ S, a x D ∈ (P D).A :=
    (eventually_all_finite hS).mpr fun x _ => ha x
  obtain ⟨D, hD⟩ := this.exists
  let e := Pi.evalRingHom (fun D => (P D).B) D
  exact bad D ⟨e.comp ψ, fun c => congrArg e (scal c), fun i => congrArg e (coord i),
    fun x hx => ⟨_, hD x hx, congrArg e (eq x)⟩⟩

/-! ## The actual shift in a Henselian setting -/

open MvPolynomial

private lemma move [Algebra (MvPolynomial I k) R]
    [IsScalarTower k (MvPolynomial I k) R] [Algebra.Smooth (MvPolynomial I k) R]
    (P : Payload R I) (clear : ∀ x, P.b * P.φ x ∈ P.A) :
    P.Moves k (algebraMap (MvPolynomial I k) R ∘ X) Set.univ := by
  obtain ⟨C', sub, hφ, clears⟩ := clears P.φ P.b clear
  let φ := P.φ.codRestrict C' hφ
  let e : C' := ⟨P.τ * P.b^2, sub (mul_mem P.hτ (pow_mem P.hb _))⟩
  let J := Ideal.span ({e} : Set C')
  have solve : Solves C' e := P.solve.enlarge _ sub _ (fun x hx => by
    rw [pow_two, mul_assoc]; exact mul_mem P.hb (clears x hx))

  -- Put the shifted scalars algebra structure on C'. Modulo J the
  -- old point respects it; thus it lifts to C'.
  let α := algebraMap (MvPolynomial I k) R
  let shift (i : I) : C' := φ (α (X i)) + e * ⟨P.δ i, sub (P.hδ i)⟩
  let β := eval₂Hom (φ.comp (α.comp C)) shift
  let := β.toAlgebra
  let q := Ideal.Quotient.mk J
  have he : q e = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have eq : (q.comp φ).comp α = q.comp β := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, β, eval₂Hom_C]
    · intro i
      simp only [RingHom.comp_apply, β, eval₂Hom_X', shift, map_add, map_mul,
        he, zero_mul, add_zero]
  let f : R →ₐ[MvPolynomial I k] (↥C' ⧸ J) :=
    { q.comp φ with commutes' := DFunLike.congr_fun eq }
  have : HenselianRing C' J := Solves.hen e solve
  obtain ⟨g, hg⟩ := OAI.RingTheory.HenselianPair.smooth_lift J f
  have map (x) : g (α x) = β x := g.commutes _
  refine ⟨C'.subtype.comp g.toRingHom, fun c => ?_, fun i => ?_, fun x _ => ?_⟩
  · rw [IsScalarTower.algebraMap_apply k (MvPolynomial I k)]
    have h : β (C c) = φ (α (C c)) := eval₂Hom_C ..
    exact congrArg C'.subtype ((map _).trans h)
  · have h : β (X i) = shift i := eval₂Hom_X' ..
    exact congrArg C'.subtype ((map _).trans h)
  · have : g x - φ x ∈ J := Ideal.Quotient.eq.mp (hg x)
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp this
    refine ⟨_, clears a a.property, ?_⟩
    rw [← sub_eq_iff_eq_add', ← mul_assoc, mul_assoc P.τ, ← pow_two]
    exact congrArg C'.subtype ha

variable {F : Type} [Field F] [Algebra k F]

private lemma package {t : I → F} {S : Finset F} (T : Subalgebra k F)
    (hS : (S : Set F) ⊆ T) (fg : T.FG) (coord : I → T) (hcoord : ∀ i, (coord i : F) = t i)
    (hm : ∀ P : Payload T I, (∀ x, P.b * P.φ x ∈ P.A) → P.Moves k coord Set.univ) :
    Nonempty (Test k t S) := by
  classical
  have fin : (T.val ⁻¹' (S : Set F)).Finite :=
    S.finite_toSet.preimage Subtype.val_injective.injOn
  obtain ⟨D, hD⟩ := compact coord fin hm
  obtain ⟨gen, hgen⟩ := fg
  refine ⟨⟨T, gen ∪ (S ∪ D.image T.val), ?_, fun _ hx =>
    Finset.mem_union_right _ (Finset.mem_union_left _ hx), coord, hcoord, ?_⟩⟩
  · rw [Finset.coe_union, Finset.coe_union, Finset.coe_image, Algebra.adjoin_union, hgen,
      sup_eq_left, Algebra.adjoin_le_iff]
    exact Set.union_subset hS (Set.image_subset_iff.mpr fun x _ => x.property)
  intro B _ A τ b δ φ ht hb hδ solve solves clears
  exact hD ⟨B, A, τ, b, δ, φ, ht, hb, hδ, solve⟩ solves
    (fun x hx => clears x (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hx))))

/-- Controlled shifts, with a fixed set of integrality tests. -/
public theorem exists_test [CharZero k] [Finite I] {t : I → F}
    (hi : AlgebraicIndependent k t) (S : Finset F) : Nonempty (Test k t S) := by
  let := (aeval t : MvPolynomial I k →ₐ[k] F).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial I k) F :=
    IsScalarTower.of_algebraMap_eq (fun c => ((aeval t).commutes c).symm)
  have inj : Function.Injective (algebraMap (MvPolynomial I k) F) := hi
  obtain ⟨T, hS, sm⟩ := smooth_ring inj S
  have hm := move (k := k) (I := I) (R := T)
  refine package (T.restrictScalars k) hS ?_ (algebraMap (MvPolynomial I k) T ∘ X)
    (fun i => aeval_X t i) hm
  have ft : Algebra.FiniteType k T :=
    Algebra.FiniteType.trans (S := MvPolynomial I k) inferInstance inferInstance
  exact (Subalgebra.fg_iff_finiteType _).mpr ft

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.QuantitativeShift
