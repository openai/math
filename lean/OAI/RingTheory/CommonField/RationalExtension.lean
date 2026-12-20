module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Smooth.Basic
public import OAI.RingTheory.CommonField.Localization

/-!
# Subalgebras of a rational function field

A `RationalExtension` presents a field by a coefficient embedding and a finite
family of independent variables. The homogeneous parts of a subalgebra generated
by monomials form a direct sum decomposition, and their coefficients can be
recovered by linear projections.

Adjoining nonzero scalar multiples of the variables to a coefficient ring gives
a polynomial algebra. When the coefficient ring is local with fraction field
equal to the coefficient field, specializing each scaled variable to one yields
a local extension that retracts onto the coefficient ring. This construction
lets a comparison of blowup charts take place in a single field.
-/

@[expose] public section

noncomputable section

universe u

namespace OAI.RingTheory.CommonField

/-- Data presenting `Ω` as `K(t j | j : J)`, over `k`. -/
structure RationalExtension
    (k K J Ω : Type u) [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra k Ω]
    [Fintype J] where
  /-- Copy of `K` inside `Ω`. -/
  ι : K →ₐ[k] Ω
  /-- Variables. -/
  t : J → Ω
  eval_injective : Function.Injective (MvPolynomial.aevalTower ι t)
  eval_fraction (x : Ω) : ∃ p q, x = MvPolynomial.aevalTower ι t p / MvPolynomial.aevalTower ι t q

namespace RationalExtension

variable {k K J Ω : Type u} [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra k Ω]
  [Fintype J] (β : RationalExtension k K J Ω)

open MvPolynomial

/-- Monomial with coefficient. -/
def term (d : J → ℕ) (c : K) : Ω := β.ι c * ∏ j, β.t j ^ d j

/-- Construct an abstract rational function field, staying in the same universe. -/
theorem exists_extension (k K J : Type u) [Field k] [Field K] [Algebra k K] [Fintype J] :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω), Nonempty (RationalExtension k K J Ω) := by
  refine ⟨FractionRing (MvPolynomial J K), inferInstance, inferInstance, ?_⟩
  let f := IsScalarTower.toAlgHom k (MvPolynomial J K) (FractionRing (MvPolynomial J K))
  let ι := f.comp (IsScalarTower.toAlgHom k K (MvPolynomial J K))
  let t (j : J) := f (X j)
  have h : aevalTower ι t = f := by
    apply AlgHom.ext
    intro p
    induction p using MvPolynomial.induction_on with
    | C => rw [aevalTower_C]; rfl
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mul_X _ _ hx => rw [map_mul, map_mul, hx, aevalTower_X]
  refine ⟨ι, t, ?_, ?_⟩
  · rw [h]
    exact IsFractionRing.injective _ _
  · intro x
    rw [h]
    obtain ⟨p, q, -, hx⟩ := IsFractionRing.div_surjective (MvPolynomial J K) x
    exact ⟨p, q, hx.symm⟩

/-- To prove that `Ω` is the fraction field of some subalgebra, check containment
of the coefficient field and variables in any intermediate field containing that
subalgebra. -/
theorem isFractionRing (B : Subalgebra k Ω)
    (hB : ∀ L : IntermediateField k Ω, B ≤ L.toSubalgebra →
      (∀ x, β.ι x ∈ L) ∧ (∀ j, β.t j ∈ L)) :
    IsFractionRing B Ω := by
  apply IsFractionRing.of_field
  intro x
  have hx : x ∈ IntermediateField.adjoin k (B : Set Ω) := by
    obtain ⟨hK, ht⟩ := hB _ (IntermediateField.subset_adjoin k (B : Set Ω))
    have hev (p) : aevalTower β.ι β.t p ∈ IntermediateField.adjoin k (B : Set Ω) :=
      eval₂_mem (f := β.ι.toRingHom) (fun _ _ ↦ hK _) ht
    obtain ⟨p, q, rfl⟩ := β.eval_fraction x
    exact div_mem (hev p) (hev q)
  rw [IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_eq] at hx
  obtain ⟨a, ha, b, hb, h⟩ := hx
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩

section Monomials

theorem t_ne_zero (j : J) : β.t j ≠ 0 := by
  rw [← aevalTower_X β.ι β.t j]
  exact (map_ne_zero_iff _ β.eval_injective).mpr (X_ne_zero j)

theorem term_zero_degree (c : K) : β.term 0 c = β.ι c := by
  simp [term]

theorem term_zero (d : J → ℕ) : β.term d 0 = 0 := by
  simp [term]

theorem term_single [DecidableEq J] (j : J) (n : ℕ) (c : K) :
    β.term (Pi.single j n) c = β.ι c * β.t j ^ n := by
  unfold term
  rw [Finset.prod_eq_single j]
  · rw [Pi.single_eq_same]
  · intro i _ h; rw [Pi.single_eq_of_ne h, pow_zero]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

theorem term_mul_term (d e : J → ℕ) (c c' : K) :
    β.term d c * β.term e c' = β.term (d + e) (c * c') := by
  unfold term
  rw [mul_mul_mul_comm, map_mul, ← Finset.prod_mul_distrib]
  simp_rw [Pi.add_apply, pow_add]

/-- Sending a coefficient to the corresponding monomial in fixed degree. -/
def termLinear (d : J → ℕ) : K →ₗ[k] Ω where
  toFun := β.term d
  map_add' _ _ := by rw [term, term, term, map_add, add_mul]
  map_smul' _ _ := by rw [term, term, map_smul, smul_mul_assoc]; rfl

/-- A choice extending monomial coefficient extraction `k`-linearly to all of `Ω`.
Only used on polynomials. -/
def coeff (d : J → ℕ) : Ω →ₗ[k] K :=
  ((lcoeff K (Finsupp.equivFunOnFinite.symm d)).restrictScalars k).comp
    (aevalTower β.ι β.t).toLinearMap.leftInverse

theorem coeff_eval (d : J → ℕ) (p : MvPolynomial J K) :
    β.coeff d (aevalTower β.ι β.t p) =
      p.coeff (Finsupp.equivFunOnFinite.symm d) := by
  change ((aevalTower β.ι β.t).toLinearMap.leftInverse
    ((aevalTower β.ι β.t).toLinearMap p)).coeff _ = _
  rw [LinearMap.leftInverse_apply_of_inj]
  exact LinearMap.ker_eq_bot.mpr β.eval_injective

theorem coeff_term (d e : J → ℕ) [Decidable (d = e)] (c : K) :
    β.coeff d (β.term e c) = if d = e then c else 0 := by
  classical
  have h : aevalTower β.ι β.t (monomial (Finsupp.equivFunOnFinite.symm e) c) = β.term e c := by
    change eval₂ _ _ _ = _
    rw [eval₂_monomial, Finsupp.prod_pow]
    rfl
  rw [← h, coeff_eval, coeff_monomial]
  exact if_congr ((Equiv.apply_eq_iff_eq _).trans eq_comm) rfl rfl

theorem coeff_term_self (d : J → ℕ) (c : K) : β.coeff d (β.term d c) = c := by
  classical
  rw [coeff_term, ite_eq_left rfl]

theorem term_eq_zero (d : J → ℕ) (c : K) : β.term d c = 0 ↔ c = 0 :=
  ⟨fun h ↦ by rw [← β.coeff_term_self d c, h, map_zero], by rintro rfl; exact β.term_zero d⟩

end Monomials

section Grading

/-- The homogeneous monomials (of fixed degree) belonging to a subalgebra. -/
def homogeneousPart (B : Subalgebra k Ω) (d : J → ℕ) : Submodule k Ω :=
  B.toSubmodule ⊓ (β.termLinear d).range

theorem mem_homogeneousPart {B : Subalgebra k Ω} {d : J → ℕ} {x : Ω} :
    x ∈ β.homogeneousPart B d ↔ x ∈ B ∧ ∃ c, β.term d c = x := Iff.rfl

theorem one_mem_homogeneousPart (B : Subalgebra k Ω) : (1 : Ω) ∈ β.homogeneousPart B 0 :=
  β.mem_homogeneousPart.mpr ⟨B.one_mem, 1, by rw [term_zero_degree, map_one]⟩

theorem homogeneousPart_mul_le (B : Subalgebra k Ω) (d e : J → ℕ) :
    β.homogeneousPart B d * β.homogeneousPart B e ≤ β.homogeneousPart B (d + e) := by
  rw [Submodule.mul_le]
  simp only [mem_homogeneousPart]
  rintro _ ⟨hx, c, rfl⟩ _ ⟨hy, c', rfl⟩
  exact ⟨B.mul_mem hx hy, _, (β.term_mul_term d e c c').symm⟩

theorem iSupIndep_homogeneousPart (B : Subalgebra k Ω) : iSupIndep (β.homogeneousPart B) := by
  classical
  intro d
  have h : (⨆ e, ⨆ (_ : e ≠ d), β.homogeneousPart B e) ≤ LinearMap.ker (β.coeff d) := by
    refine iSup_le fun e ↦ iSup_le fun h x hx ↦ ?_
    obtain ⟨-, c, rfl⟩ := β.mem_homogeneousPart.mp hx
    rw [LinearMap.mem_ker, coeff_term, ite_eq_right (Ne.symm h)]
  rw [Submodule.disjoint_def]
  intro x hx hx'
  obtain ⟨-, c, rfl⟩ := β.mem_homogeneousPart.mp hx
  have hc := h hx'
  rw [LinearMap.mem_ker, coeff_term_self] at hc
  rw [hc, term_zero]

omit [Fintype J] in
private theorem adjoin_le_sum {s : Set Ω} (P : (J → ℕ) → Submodule k Ω) (h1 : 1 ∈ P 0)
    (hm : ∀ d e, P d * P e ≤ P (d + e)) (hs : ∀ x ∈ s, ∃ d, x ∈ P d) :
    (Algebra.adjoin k s).toSubmodule ≤ ⨆ d, P d := by
  let M := ⨆ d, P d
  have hone : (1 : Ω) ∈ M := le_iSup P 0 h1
  have hmul : M * M ≤ M := by
    rw [show M = ⨆ d, P d from rfl, Submodule.iSup_mul]
    refine iSup_le fun d ↦ ?_
    rw [Submodule.mul_iSup]
    exact iSup_le fun e ↦ (hm d e).trans (le_iSup P _)
  change Algebra.adjoin k s ≤ M.toSubalgebra hone (fun x y hx hy ↦
    Submodule.mul_le.mp hmul x hx y hy)
  apply Algebra.adjoin_le
  intro x hx
  obtain ⟨d, hd⟩ := hs x hx
  exact le_iSup P d hd

/-- Generation by monomials implies homogeneity. -/
theorem iSup_homogeneousPart_adjoin {s : Set Ω} (hs : ∀ x ∈ s, ∃ d c, β.term d c = x) :
    (⨆ d, β.homogeneousPart (Algebra.adjoin k s) d) = (Algebra.adjoin k s).toSubmodule := by
  apply le_antisymm (iSup_le fun _ ↦ inf_le_left)
  apply adjoin_le_sum _ (β.one_mem_homogeneousPart _) (β.homogeneousPart_mul_le _)
  intro x hx
  obtain ⟨d, hd⟩ := hs x hx
  exact ⟨d, β.mem_homogeneousPart.mpr ⟨Algebra.subset_adjoin hx, hd⟩⟩

/-- If the allowed coefficients are closed under multiplication, and an algebra
is generated by monomials with allowed coefficients, every monomial belonging
to the algebra has allowed coefficient. -/
theorem coeff_mem_adjoin {s : Set Ω} (M : (J → ℕ) → Submodule k K) (h1 : 1 ∈ M 0)
    (hm : ∀ d e, M d * M e ≤ M (d + e))
    (hs : ∀ x ∈ s, ∃ d c, c ∈ M d ∧ β.term d c = x)
    {d : J → ℕ} {c : K} (hx : β.term d c ∈ Algebra.adjoin k s) : c ∈ M d := by
  let P e := (M e).map (β.termLinear e)
  have mem (e) (x) : x ∈ P e ↔ ∃ c ∈ M e, β.term e c = x := Iff.rfl
  have hsum : (Algebra.adjoin k s).toSubmodule ≤ ⨆ e, P e := by
    apply adjoin_le_sum
    · exact (mem ..).mpr ⟨1, h1, by rw [term_zero_degree, map_one]⟩
    · intro e f
      rw [Submodule.mul_le]
      simp only [mem]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨a * b, Submodule.mul_le.mp (hm e f) a ha b hb, (β.term_mul_term e f a b).symm⟩
    · simpa only [mem] using hs
  have hcoeff : (⨆ e, P e) ≤ (M d).comap (β.coeff d) := by
    refine iSup_le fun e y hy ↦ ?_
    obtain ⟨b, hb, rfl⟩ := (mem ..).mp hy
    classical
    rw [Submodule.mem_comap, coeff_term]
    split
    · subst e; exact hb
    · exact Submodule.zero_mem _
  rw [← β.coeff_term_self d c]
  exact hcoeff (hsum hx)

end Grading

section PolynomialRing

variable (R : Subalgebra k K) (g : J → K)

/-- Evaluate polynomials over `R` using the scaled variables `g j * t j`. -/
def scaledEval : MvPolynomial J R →ₐ[k] Ω :=
  aevalTower (β.ι.comp R.val) (fun j ↦ β.ι (g j) * β.t j)

theorem scaledEval_C (x : R) : β.scaledEval R g (C x) = β.ι x := aevalTower_C ..

theorem scaledEval_X (j : J) :
    β.scaledEval R g (X j) = β.ι (g j) * β.t j := aevalTower_X ..

theorem scaledEval_monomial (d : J →₀ ℕ) (a : R) :
    β.scaledEval R g (monomial d a) = β.term d (a * ∏ j, g j ^ d j) := by
  change eval₂ _ _ _ = _
  rw [eval₂_monomial, Finsupp.prod_pow, term, map_mul, map_prod, mul_assoc (β.ι _),
    ← Finset.prod_mul_distrib]
  simp_rw [map_pow, mul_pow]
  rfl

theorem coeff_scaledEval (d : J →₀ ℕ) (p : MvPolynomial J R) :
    β.coeff d (β.scaledEval R g p) = p.coeff d * (∏ j, g j ^ d j : K) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [scaledEval_monomial, coeff_term, coeff_monomial]
    by_cases h : e = d
    · subst e; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (fun h' ↦ h (DFunLike.coe_injective h'.symm)), ite_eq_right h]
      exact (zero_mul _).symm
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← add_mul, AddMonoidAlgebra.coeff_add]
    rfl

theorem scaledEval_injective (hg : ∀ j, g j ≠ 0) : Function.Injective (β.scaledEval R g) := by
  intro p q h
  apply MvPolynomial.ext
  intro d
  have hd := congrArg (β.coeff d) h
  rw [coeff_scaledEval, coeff_scaledEval] at hd
  exact Subtype.ext (mul_right_cancel₀
    (Finset.prod_ne_zero_iff.mpr (fun j _ ↦ pow_ne_zero _ (hg j))) hd)

/-- Adjoin `g j * t j` to a copy of `R` in `Ω`. -/
def scaledPolynomialRing : Subalgebra k Ω := (β.scaledEval R g).range

theorem map_le_scaledPolynomialRing : R.map β.ι ≤ β.scaledPolynomialRing R g := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, β.scaledEval_C R g ⟨x, hx⟩⟩

theorem var_mem_scaledPolynomialRing (j : J) : β.ι (g j) * β.t j ∈ β.scaledPolynomialRing R g :=
  ⟨_, β.scaledEval_X R g j⟩

variable {R g}

theorem scaledPolynomialRing_le {S : Subalgebra k Ω} (h : R.map β.ι ≤ S)
    (ht : ∀ j, β.ι (g j) * β.t j ∈ S) : β.scaledPolynomialRing R g ≤ S := by
  rintro _ ⟨p, rfl⟩
  exact eval₂_mem (f := (β.ι.comp R.val).toRingHom) (p := p)
    (fun _ _ ↦ h ⟨_, (p.coeff _).property, rfl⟩) ht

variable (R)

/-- When the scale factors are nonzero this gives a polynomial algebra over `R`. -/
def scaledPolynomialRingEquiv (hg : ∀ j, g j ≠ 0) : MvPolynomial J R ≃ₐ[k] β.scaledPolynomialRing R g :=
  AlgEquiv.ofInjective _ (β.scaledEval_injective R g hg)

theorem coe_scaledPolynomialRingEquiv_apply (hg : ∀ j, g j ≠ 0) (p : MvPolynomial J R) :
    (β.scaledPolynomialRingEquiv R hg p : Ω) = β.scaledEval R g p := rfl

theorem formallySmooth_scaledPolynomialRing [Algebra.FormallySmooth k R] (hg : ∀ j, g j ≠ 0) :
    Algebra.FormallySmooth k (β.scaledPolynomialRing R g) := by
  have : Algebra.FormallySmooth k (MvPolynomial J R) := .comp k R _
  exact .of_equiv (β.scaledPolynomialRingEquiv R hg)

/-- There is a retraction evaluating each scaled variable to one. -/
theorem exists_retract_scaledPolynomialRing (hg : ∀ j, g j ≠ 0) :
    ∃ φ : β.scaledPolynomialRing R g →ₐ[k] R,
      (∀ (x : R) (hx : β.ι x ∈ β.scaledPolynomialRing R g), φ ⟨_, hx⟩ = x) ∧
      ∀ j, φ ⟨_, β.var_mem_scaledPolynomialRing R g j⟩ = 1 := by
  let e := β.scaledPolynomialRingEquiv R hg
  let v := aevalTower (AlgHom.id k R) (fun _ : J ↦ 1)
  refine ⟨v.comp e.symm.toAlgHom, ?_, ?_⟩
  · intro x hx
    have h : e (C x) = ⟨_, hx⟩ := Subtype.ext (β.scaledEval_C R g x)
    rw [← h]
    change v (e.symm _) = _
    rw [e.symm_apply_apply]
    exact aevalTower_C ..
  · intro j
    have h : e (X j) = ⟨_, β.var_mem_scaledPolynomialRing R g j⟩ := Subtype.ext (β.scaledEval_X R g j)
    rw [← h]
    change v (e.symm _) = _
    rw [e.symm_apply_apply]
    exact aevalTower_X ..

end PolynomialRing

end RationalExtension

section VariableMultiple

variable {k K J Ω : Type u} [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra k Ω]
  [Fintype J]

/-- The copy of `U` multiplied by the variable `β.t j`. -/
def variableMultiple (β : RationalExtension k K J Ω) (U : Submodule k K) (j : J) : Submodule k Ω :=
  U.map β.ι.toLinearMap * (k ∙ β.t j)

variable {β : RationalExtension k K J Ω} {U : Submodule k K} {j : J}

theorem mem_variableMultiple {x : Ω} :
    x ∈ variableMultiple β U j ↔ ∃ c ∈ U, β.ι c * β.t j = x := by
  rw [variableMultiple, Submodule.mem_mul_span_singleton]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hx⟩
    exact ⟨c, hc, hx⟩
  · rintro ⟨c, hc, hx⟩
    exact ⟨_, ⟨c, hc, rfl⟩, hx⟩

theorem mul_mem_variableMultiple {c : K} (h : c ∈ U) : β.ι c * β.t j ∈ variableMultiple β U j :=
  mem_variableMultiple.mpr ⟨c, h, rfl⟩

theorem variableMultiple_le {V : Submodule k Ω} :
    variableMultiple β U j ≤ V ↔ ∀ c ∈ U, β.ι c * β.t j ∈ V := by
  constructor
  · exact fun h _ hc ↦ h (mul_mem_variableMultiple hc)
  · intro h x hx
    obtain ⟨_, hc, rfl⟩ := mem_variableMultiple.mp hx
    exact h _ hc

end VariableMultiple

/-! ### Local retraction after adjoining scaled variables -/

variable {k K J Ω : Type u} [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra k Ω]

/-- A retraction implies that the smaller ring equals the contraction
of the larger, assuming fullness of the smaller fraction field. -/
private theorem contraction {R : Subalgebra k K} [IsFractionRing R K]
    (ι : K →ₐ[k] Ω) {S : Subalgebra k Ω}
    (f : R →ₐ[k] S) (hf : ∀ x, (f x : Ω) = ι x)
    (φ : S →ₐ[k] R) (hφ : Function.LeftInverse φ f) :
    S.comap ι = R := by
  apply le_antisymm
  · intro x hx
    let y : S := ⟨ι x, hx⟩
    obtain ⟨⟨a, b⟩, he⟩ := IsLocalization.surj (nonZeroDivisors R) x
    change x * (b.val : K) = a at he
    have hb : (b.val : K) ≠ 0 := fun h ↦
      (mem_nonZeroDivisors_iff_ne_zero.mp b.property) (Subtype.ext h)
    have hy : y * f b.val = f a := by
      apply Subtype.ext
      change ι x * (f b.val : Ω) = _
      rw [hf, hf, ← map_mul, he]
    have h := congrArg φ hy
    rw [map_mul, hφ, hφ] at h
    have eq : (φ y : K) = x :=
      mul_right_cancel₀ hb ((congrArg (fun z : R ↦ (z : K)) h).trans he.symm)
    exact eq ▸ (φ y).property
  · intro x hx
    change ι (⟨x, hx⟩ : R) ∈ S
    exact hf ⟨x, hx⟩ ▸ (f ⟨x, hx⟩).property

/-- Lift `R` to a local ring in `Ω`, by localizing the polynomial ring
on scaled variables at the center of their specialization to `1`. -/
theorem RationalExtension.exists_localizationOf_scaledPolynomialRing [Fintype J]
    (β : RationalExtension k K J Ω) (R : Subalgebra k K) [IsLocalRing R] [IsFractionRing R K]
    {g : J → K} (hg : ∀ j, g j ≠ 0) :
    ∃ (S : Subalgebra k Ω) (_ : IsLocalRing S),
      LocalizationOf (β.scaledPolynomialRing R g) S ∧ S.comap β.ι = R ∧
        (∀ j, UnitIn S (β.ι (g j) * β.t j)) ∧
        ∃ (f : R →ₐ[k] S) (φ : S →ₐ[k] R),
          (∀ x, (f x : Ω) = β.ι x) ∧ IsLocalHom φ ∧ Function.LeftInverse φ f := by
  obtain ⟨v, hv, ht⟩ := β.exists_retract_scaledPolynomialRing R hg
  obtain ⟨S, hS, hl, φ, hφ, he⟩ := exists_localizationOf_extension v
  let f₀ : R →ₐ[k] β.scaledPolynomialRing R g :=
    (β.ι.comp R.val).codRestrict _ (fun x ↦ β.map_le_scaledPolynomialRing R g ⟨_, x.property, rfl⟩)
  let f := (Subalgebra.inclusion hl.le).comp f₀
  have hf : Function.LeftInverse φ f := fun x ↦ (he (f₀ x)).trans (hv x (f₀ x).property)
  refine ⟨S, hS, hl, contraction β.ι f (fun _ ↦ rfl) φ hf, ?_, f, φ, fun _ ↦ rfl, hφ, hf⟩
  intro j
  have hu : IsUnit (Subalgebra.inclusion hl.le ⟨_, β.var_mem_scaledPolynomialRing R g j⟩) := by
    rw [← isUnit_map_iff φ, he, ht]
    exact isUnit_one
  exact UnitIn.coe_iff.mpr hu

end OAI.RingTheory.CommonField
