module

public import OAI.RingTheory.AbsoluteDerivation.Basic
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Evaluation and change of rings for absolute derivations

A derivation factors through a quotient precisely when it vanishes on the kernel,
and it extends uniquely along a localization. In positive characteristic it vanishes
on the image of a perfect ground ring.

For a field-valued derivation, the values on a family can be prescribed freely
precisely when the evaluation functionals are linearly independent. Starting with
such a family, `AbsoluteDerivation.extend_evals` selects extra coordinates from
any larger family that determines all derivations. Bijectivity of evaluation
persists under extension of the target field.

For rings essentially of finite type over a perfect ground ring of positive
characteristic, finitely many coordinates determine every derivation.
-/

public section

namespace OAI.RingTheory.AbsoluteDerivation

open Function

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

section
variable (f : B →+* C) (g : A →+* B)

theorem precomp_injective_of_surjective (h : Surjective g) : Injective (precomp f g) := by
  intro D E he
  ext b
  obtain ⟨a, rfl⟩ := h b
  exact DFunLike.congr_fun he a

/-- The range of precomposition with a surjection consists of the derivations
killing its kernel. -/
theorem mem_range_precomp_of_surjective (h : Surjective g) (D : AbsoluteDerivation (f.comp g)) :
    D ∈ LinearMap.range (precomp f g) ↔ ∀ a, g a = 0 → D a = 0 := by
  constructor
  · rintro ⟨E, rfl⟩ a ha
    rw [precomp_apply, ha, map_zero]
  intro hD
  have hk : RingHom.ker g ≤ RingHom.ker D.dual := by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    apply TrivSqZeroExt.ext
    · simp [ha]
    · simp [hD a ha]
  let d := g.liftOfSurjective h ⟨D.dual, hk⟩
  have hd (a) : d (g a) = D.dual a := g.liftOfSurjective_comp_apply ..
  have hfst (b) : (d b).fst = f b := by
    obtain ⟨a, rfl⟩ := h b
    rw [hd, dual_fst, RingHom.comp_apply]
  refine ⟨ofDual d hfst, AbsoluteDerivation.ext fun a => ?_⟩
  rw [precomp_apply, ofDual_apply, hd, dual_snd]

theorem precomp_bijective_of_bijective (h : Bijective g) : Bijective (precomp f g) := by
  refine ⟨precomp_injective_of_surjective f g h.2, fun D => ?_⟩
  apply (mem_range_precomp_of_surjective f g h.2 D).mpr
  intro a ha
  rw [h.1 (ha.trans (map_zero g).symm), map_zero]

theorem postcomp_injective_of_injective (h : Injective f) : Injective (postcomp f g) := by
  intro D E he
  exact AbsoluteDerivation.ext fun a => h (DFunLike.congr_fun he a)

end

theorem mem_range_precomp_quotient (I : Ideal A) (f : A ⧸ I →+* C)
    (D : AbsoluteDerivation (f.comp (Ideal.Quotient.mk I))) :
    D ∈ LinearMap.range (precomp f (Ideal.Quotient.mk I)) ↔ ∀ a ∈ I, D a = 0 := by
  simp only [mem_range_precomp_of_surjective _ _ Ideal.Quotient.mk_surjective,
    Ideal.Quotient.eq_zero_iff_mem]

theorem mem_range_precomp_of_span_ker (f : B →+* C) (g : A →+* B)
    (h : Surjective g) (s : Set A) (hs : Ideal.span s = RingHom.ker g)
    (D : AbsoluteDerivation (f.comp g)) :
    D ∈ LinearMap.range (precomp f g) ↔ ∀ a ∈ s, D a = 0 := by
  have he (a) (ha : a ∈ s) : g a = 0 := by
    rw [← RingHom.mem_ker, ← hs]
    exact Ideal.subset_span ha
  rw [mem_range_precomp_of_surjective _ _ h]
  constructor
  · exact fun H a ha => H a (he a ha)
  intro H a ha
  have hk : Ideal.span s ≤ RingHom.ker D.dual := by
    rw [Ideal.span_le]
    intro x hx
    rw [SetLike.mem_coe, RingHom.mem_ker]
    apply TrivSqZeroExt.ext
    · simp [he x hx]
    · simp [H x hx]
  rw [hs] at hk
  exact congrArg TrivSqZeroExt.snd (RingHom.mem_ker.mp (hk (RingHom.mem_ker.mpr ha)))

theorem precomp_bijective_of_isLocalization [Algebra A B] (M : Submonoid A)
    [IsLocalization M B] (f : B →+* C) :
    Bijective (precomp f (algebraMap A B)) := by
  constructor
  · intro D E h
    exact dual_injective (IsLocalization.ringHom_ext M (congrArg dual h))
  intro D
  have hu (m : M) : IsUnit (D.dual m) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, dual_fst]
    exact (IsLocalization.map_units B m).map f
  let d : B →+* DualNumber C := IsLocalization.lift hu
  have hd (a) : d (algebraMap A B a) = D.dual a := IsLocalization.lift_eq hu a
  have hdf : (TrivSqZeroExt.fstHom C C C).toRingHom.comp d = f := by
    refine IsLocalization.ringHom_ext M (RingHom.ext fun a => ?_)
    change (d (algebraMap A B a)).fst = _
    rw [hd, dual_fst]
  have hfst (b) : (d b).fst = f b := DFunLike.congr_fun hdf b
  refine ⟨ofDual d hfst, AbsoluteDerivation.ext fun a => ?_⟩
  rw [precomp_apply, ofDual_apply, hd, dual_snd]

theorem apply_eq_zero_of_perfect (p : ℕ) [PerfectRing A p] [CharP A p] {f : A →+* B}
    (D : AbsoluteDerivation f) (a : A) : D a = 0 := by
  obtain ⟨b, hb⟩ := (PerfectRing.bijective_frobenius (R := A) (p := p)).surjective a
  rw [← hb]
  exact D.apply_pow_charP_eq_zero p b

theorem comp_eq_zero_of_perfect {f : B →+* C} (D : AbsoluteDerivation f) (p : ℕ) [PerfectRing A p] [CharP A p]
    (g : A →+* B) (a : A) : D (g a) = 0 :=
  (precomp f g D).apply_eq_zero_of_perfect p a

theorem algebraMap_eq_zero_of_perfect [Algebra A B] {f : B →+* C} (D : AbsoluteDerivation f)
    (p : ℕ) [PerfectRing A p] [CharP A p] (a : A) : D (algebraMap A B a) = 0 :=
  D.comp_eq_zero_of_perfect p (algebraMap A B) a

section
variable {ι : Type*}

/-- Transfer injectivity of tuple-evaluation along a map `g` that induces
injective pullback of derivations (e.g., localization or surjection). -/
theorem evals_injective_of_precomp_injective (f : B →+* C) (g : A →+* B) (x : ι → A)
    (hg : Injective (precomp f g)) (hx : Injective (evals (f.comp g) x)) :
    Injective (evals f (g ∘ x)) :=
  hx.comp hg

theorem evals_injective_iff_of_precomp_bijective (f : B →+* C) (g : A →+* B) (x : ι → A)
    (hg : Bijective (precomp f g)) :
    Injective (evals f (g ∘ x)) ↔ Injective (evals (f.comp g) x) := by
  refine ⟨fun H D E he => ?_, evals_injective_of_precomp_injective f g x hg.1⟩
  obtain ⟨D, rfl⟩ := hg.2 D
  obtain ⟨E, rfl⟩ := hg.2 E
  exact congrArg (precomp f g) (H he)

theorem evals_surjective_iff_of_precomp_surjective (f : B →+* C) (g : A →+* B) (x : ι → A)
    (hg : Surjective (precomp f g)) :
    Surjective (evals f (g ∘ x)) ↔ Surjective (evals (f.comp g) x) := by
  refine ⟨fun H y => ?_, fun H => H.comp hg⟩
  obtain ⟨D, h⟩ := H y
  exact ⟨precomp f g D, h⟩

/-- Extensionality on algebra generators. -/
theorem ext_adjoin [Algebra A B] {f : B →+* C} {D E : AbsoluteDerivation f}
    (s : Set B) (hs : Algebra.adjoin A s = ⊤)
    (hk : ∀ a : A, D (algebraMap A B a) = E (algebraMap A B a))
    (he : ∀ x ∈ s, D x = E x) : D = E := by
  ext b
  have hb : b ∈ Algebra.adjoin A s := hs.symm ▸ Algebra.mem_top
  exact Algebra.adjoin_induction he hk
    (fun _ _ _ _ hx hy => by rw [map_add, map_add, hx, hy])
    (fun _ _ _ _ hx hy => by rw [leibniz, leibniz, hx, hy]) hb

theorem evals_injective_of_adjoin [Algebra A B] (p : ℕ) [PerfectRing A p] [CharP A p]
    (f : B →+* C) (x : ι → B) (h : Algebra.adjoin A (Set.range x) = ⊤) :
    Injective (evals f x) := by
  intro D E he
  refine ext_adjoin _ h (fun a => (D.algebraMap_eq_zero_of_perfect p a).trans
    (E.algebraMap_eq_zero_of_perfect p a).symm) ?_
  rintro _ ⟨i, rfl⟩
  exact congrFun he i

end

/-! ## Coordinates for derivations -/

variable {ι : Type*}

theorem evals_surjective_of_single [Finite ι] [DecidableEq ι] (f : A →+* B) (x : ι → A)
    (h : ∀ i, ∃ D : AbsoluteDerivation f, ∀ j, D (x j) = if j = i then 1 else 0) :
    Surjective (evals f x) := by
  let := Fintype.ofFinite ι
  choose D hD using h
  intro y
  exact ⟨∑ i, y i • D i, funext fun j => by simp [hD]⟩

/-- Independence (surjectivity of tangent evaluation) ascends along a target change. -/
theorem evals_surjective_postcomp [Finite ι] (f : B →+* C) (g : A →+* B) (x : ι → A)
    (h : Surjective (evals g x)) : Surjective (evals (f.comp g) x) := by
  classical
  apply evals_surjective_of_single
  intro i
  obtain ⟨D, hD⟩ := h (fun j => if j = i then 1 else 0)
  refine ⟨postcomp f g D, fun j => ?_⟩
  have hx : D (x j) = _ := congrFun hD j
  rw [postcomp_apply, hx, apply_ite f, map_one, map_zero]

/-- Test a derivation over an algebra via a linear form. -/
@[expose] def contract [Algebra B C] (g : A →+* B)
    (D : AbsoluteDerivation ((algebraMap B C).comp g)) (φ : Module.Dual B C) : AbsoluteDerivation g :=
  ⟨fun a => φ (D a), fun _ _ => by rw [map_add, map_add], fun a b => by
    rw [leibniz, map_add, RingHom.comp_apply, RingHom.comp_apply,
      ← Algebra.smul_def, mul_comm (D a), ← Algebra.smul_def,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (g b)]⟩

variable {K : Type*} [Field K]

theorem evals_injective_postcomp (f : K →+* C) (g : A →+* K) (x : ι → A)
    (h : Injective (evals g x)) : Injective (evals (f.comp g) x) := by
  let := f.toAlgebra
  intro D E hDE
  ext a
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  have he : contract g D φ = contract g E φ :=
    h (funext fun i => congrArg φ (congrFun hDE i))
  rw [map_sub, sub_eq_zero]
  exact DFunLike.congr_fun he a

section
variable [Nontrivial C]

theorem evals_injective_postcomp_iff (f : K →+* C) (g : A →+* K) (x : ι → A) :
    Injective (evals (f.comp g) x) ↔ Injective (evals g x) := by
  refine ⟨fun H D E h => ?_, evals_injective_postcomp f g x⟩
  exact postcomp_injective_of_injective f g f.injective
    (H (funext fun i => congrArg f (congrFun h i)))

theorem evals_surjective_postcomp_iff [Finite ι] (f : K →+* C) (g : A →+* K) (x : ι → A) :
    Surjective (evals (f.comp g) x) ↔ Surjective (evals g x) := by
  refine ⟨fun H y => ?_, evals_surjective_postcomp f g x⟩
  let := f.toAlgebra
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := C))
  obtain ⟨D, hD⟩ := H fun i => y i • (1 : C)
  refine ⟨contract g D φ, funext fun i => ?_⟩
  have he : D (x i) = _ := congrFun hD i
  change φ (D (x i)) = _
  rw [he, map_smul, hφ, smul_eq_mul, mul_one]

theorem evals_bijective_postcomp_iff [Finite ι] (f : K →+* C) (g : A →+* K) (x : ι → A) :
    Bijective (evals (f.comp g) x) ↔ Bijective (evals g x) :=
  and_congr (evals_injective_postcomp_iff f g x) (evals_surjective_postcomp_iff f g x)

end

theorem eval_add (f : A →+* B) (a b : A) : eval f (a + b) = eval f a + eval f b :=
  LinearMap.ext fun D => map_add D _ _

theorem eval_mul (f : A →+* B) (a b : A) : eval f (a * b) = f a • eval f b + f b • eval f a :=
  LinearMap.ext fun D => by simp only [eval_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, leibniz, mul_comm (D a)]

section Dimension

open Module (finrank)

variable {R : Type*} [CommRing R] [Finite ι] {x : ι → R}

/-- A finite family on which derivations are freely and uniquely specified gives
the dimension of the space of derivations. -/
theorem finrank_of_evals_bijective {f : R →+* K} (hx : Bijective (evals f x)) :
    finrank K (AbsoluteDerivation f) = Nat.card ι := by
  let := Fintype.ofFinite ι
  rw [(LinearEquiv.ofBijective _ hx).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

/-- If the family determines derivations, its size bounds their dimension. -/
theorem finrank_le_of_evals_injective {f : R →+* K} (hx : Injective (evals f x)) :
    finrank K (AbsoluteDerivation f) ≤ Nat.card ι := by
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, ← Module.finrank_fintype_fun_eq_card K]
  exact LinearMap.finrank_le_finrank_of_injective hx

end Dimension

variable (f : A →+* K)

/-- Independence can be tested by specializing a dual vector, since any linear functional
on `(AbsoluteDerivation f)*` defines a derivation by restriction to vectors coming from ring elements. -/
theorem evals_surjective_iff_linearIndependent (x : ι → A) :
    Surjective (evals f x) ↔ LinearIndependent K (fun i => eval f (x i)) := by
  constructor
  · intro h
    refine linearIndependent_iff'.mpr fun s g he i hi => ?_
    classical
    obtain ⟨D, hD⟩ := h (fun j => if j = i then 1 else 0)
    have hx (j) : D (x j) = _ := congrFun hD j
    simpa [LinearMap.sum_apply, hx, hi] using DFunLike.congr_fun he D
  · intro h y
    obtain ⟨φ, hφ⟩ := ((Module.Basis.span h).constr K y).exists_extend
    let D : AbsoluteDerivation f := ⟨fun a => φ (eval f a),
      fun _ _ => by rw [eval_add, map_add],
      fun a b => by rw [eval_mul, map_add, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul, mul_comm (f b)]⟩
    refine ⟨D, funext fun i => ?_⟩
    have e := DFunLike.congr_fun hφ (Module.Basis.span h i)
    rw [Module.Basis.constr_basis, Module.Basis.span_apply] at e
    exact e

/-- Select coordinates forming a basis from any generating family. More generally,
one can retain any subfamily on which derivations can be freely prescribed. -/
theorem extend_evals_subtype (x : ι → A) (s : Set ι)
    (hs : Surjective (evals f (fun i : s => x i))) (hx : Injective (evals f x)) :
    ∃ t : Set ι, s ⊆ t ∧ Bijective (evals f (fun i : t => x i)) := by
  let e (i : ι) := eval f (x i)
  rw [evals_surjective_iff_linearIndependent] at hs
  have hs' : LinearIndepOn K e s := hs
  let t := hs'.extend (Set.subset_univ s)
  refine ⟨t, hs'.subset_extend _, ?_, ?_⟩
  · intro D E he
    refine hx (funext fun i => ?_)
    have hi : e i ∈ Submodule.span K (e '' t) :=
      hs'.image_subset_span_image_extend _ (Set.mem_image_of_mem _ (Set.mem_univ i))
    change (e i) D = (e i) E
    generalize e i = u at hi ⊢
    induction hi using Submodule.span_induction with
    | mem _ h => rcases h with ⟨j, hj, rfl⟩; exact congrFun he ⟨j, hj⟩
    | zero => rfl
    | add _ _ _ _ h₁ h₂ => rw [LinearMap.add_apply, LinearMap.add_apply, h₁, h₂]
    | smul _ _ _ h => rw [LinearMap.smul_apply, LinearMap.smul_apply, h]
  · rw [evals_surjective_iff_linearIndependent]
    exact hs'.linearIndepOn_extend _

theorem exists_evals_subtype (x : ι → A) (hx : Injective (evals f x)) :
    ∃ t : Set ι, Bijective (evals f (fun i : t => x i)) := by
  obtain ⟨t, _, ht⟩ := extend_evals_subtype f x ∅
    (fun _ => ⟨0, funext fun i => isEmptyElim i⟩) hx
  exact ⟨t, ht⟩

/-- Extend the coordinates `x` by a subfamily of `y` so that evaluation is bijective. -/
theorem extend_evals {ι' : Type*} (x : ι → A) (y : ι' → A)
    (hx : Surjective (evals f x)) (hy : Injective (evals f (Sum.elim x y))) :
    ∃ s : Set ι', Bijective (evals f (Sum.elim x (fun i : s => y i))) := by
  let iL : ι → ι ⊕ ι' := Sum.inl
  have hs : Surjective (evals f (fun j : Set.range iL => Sum.elim x y j)) := by
    intro z
    obtain ⟨D, hD⟩ := hx (fun i => z ⟨iL i, i, rfl⟩)
    refine ⟨D, ?_⟩
    funext j; rcases j with ⟨_, i, rfl⟩
    exact congrFun hD i
  obtain ⟨t, ht, hj, hk⟩ := extend_evals_subtype f _ _ hs hy
  let s : Set ι' := Sum.inr ⁻¹' t
  refine ⟨s, ?_, ?_⟩
  · intro D E h
    apply hj
    funext j
    rcases j with ⟨i | i, hi⟩
    · exact congrFun h (.inl i)
    · exact congrFun h (.inr ⟨i, hi⟩)
  · intro z
    let z' : (j : ι ⊕ ι') → j ∈ t → K :=
      Sum.rec (fun i _ => z (.inl i)) (fun i hi => z (.inr ⟨i, hi⟩))
    obtain ⟨D, hD⟩ := hk (fun i => z' i i.prop)
    refine ⟨D, ?_⟩
    funext j
    rcases j with i | ⟨i, hi⟩
    · exact congrFun hD ⟨.inl i, ht ⟨i, rfl⟩⟩
    · exact congrFun hD ⟨.inr i, hi⟩

/-! ## Finiteness over a perfect base -/

open Algebra.EssFiniteType

theorem evals_finset_injective (R : Type*) [CommRing R] [Algebra R A]
    [Algebra.EssFiniteType R A] (p : ℕ) [PerfectRing R p] [CharP R p] (φ : A →+* B) :
    Injective (evals φ (fun i : finset R A => i.1)) := by
  intro D E h
  let := (D.dual.comp (algebraMap R A)).toAlgebra
  let d : A →ₐ[R] DualNumber B := ⟨D.dual, fun _ => rfl⟩
  have he (r) : E.dual (algebraMap R A r) = algebraMap R (DualNumber B) r :=
    TrivSqZeroExt.ext rfl ((E.algebraMap_eq_zero_of_perfect p r).trans (D.algebraMap_eq_zero_of_perfect p r).symm)
  let e : A →ₐ[R] DualNumber B := ⟨E.dual, he⟩
  have de : d = e := Algebra.EssFiniteType.algHom_ext _ d e fun a ha =>
    TrivSqZeroExt.ext rfl (congrFun h ⟨a, ha⟩)
  exact dual_injective (congrArg AlgHom.toRingHom de)

theorem finite_of_essFiniteType (R : Type*) [CommRing R] [Algebra R A] [Algebra.EssFiniteType R A]
    (p : ℕ) [PerfectRing R p] [CharP R p] : Module.Finite K (AbsoluteDerivation f) :=
  Module.Finite.of_injective _ (evals_finset_injective R p f)

end OAI.RingTheory.AbsoluteDerivation
