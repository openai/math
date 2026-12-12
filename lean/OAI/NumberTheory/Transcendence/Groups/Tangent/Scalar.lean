module

public import OAI.NumberTheory.Transcendence.Groups.Tangent.Vector
public import OAI.NumberTheory.Transcendence.Groups.Affine.Units

/-!
# Tangents on scalar and matrix spaces

Also:
* locality properties of tangents;
* principal open immersions;
* tangent maps for semilinear morphisms;
* the additive group, via the `Multiplicative` type synonym.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Function Module Matrix

variable {X Y : Type} [Preaffine X] [Preaffine Y]

/-! ## Locality at a point -/

namespace ZTangent

variable {x : X}

theorem eval_zero_of_local (D : ZTangent x)
    {f : X → ℂ} (hf : Regular f) {s : Set X} (hs : ZOpen s)
    (hx : x ∈ s) (h : ∀ y ∈ s, f y = 0) : D.eval f = 0 := by
  obtain ⟨g, hg, hsub⟩ := hs.exists_coord hx
  have he (y) : f y * g.val y = 0 := by
    by_cases hy : g.val y = 0
    · rw [hy, mul_zero]
    · rw [h _ (hsub hy), zero_mul]
  have eq := D.eval_mul hf (regular_coord g)
  rw [eval_congr _ he, eval_const, h _ hx, zero_mul, add_zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_right hg

theorem eval_eq_of_local (D : ZTangent x)
    {f g : X → ℂ} (hf : Regular f) (hg : Regular g)
    {s : Set X} (hs : ZOpen s) (hx : x ∈ s) (h : Set.EqOn f g s) :
    D.eval f = D.eval g := by
  rw [← sub_eq_zero, ← D.eval_sub hf hg]
  exact eval_zero_of_local D (hf.sub hg) hs hx fun _ hy => sub_eq_zero.mpr (h hy)

end ZTangent

theorem ZInducing.dmapTo_bijective {f : X → Y} (hf : ZInducing f)
    {x : X} {y : Y} (e : f x = y)
    {s : Set Y} (hs : ZOpen s) (hy : y ∈ s)
    (hr : s ⊆ zClosure (Set.range f)) :
    Bijective (hf.regular.dmapTo e) := by
  refine ⟨hf.dmapTo_injective e, fun D => (hf.mem_range_dmapTo_iff e).mpr ?_⟩
  intro g hg he
  refine D.eval_zero_of_local hg hs hy (fun z hz => ?_)
  exact zClosure_minimal (Set.range_subset_iff.mpr he) hg.zClosed_eq_zero (hr hz)

theorem ZOpen.bijective_dmap_val {s : Set X} (hs : ZOpen s) (x : s) :
    Bijective (regular_subtype_val.dmap x) :=
  zInducing_subtype_val.dmapTo_bijective rfl hs x.prop
    (fun y hy => subset_zClosure ⟨⟨y, hy⟩, rfl⟩)

/-- Finite dimensionality also for spaces merely of finite type. -/
instance (priority := 100) [ZFiniteType X] (x : X) : FiniteDimensional ℂ (ZTangent x) := by
  obtain ⟨n, f, hf⟩ := exists_zInducing_fin X
  exact FiniteDimensional.of_injective _ (hf.dmapTo_injective (x := x) rfl)

open TrivSqZeroExt ZTangent in
theorem PrincipalChart.dmapTo_bijective {f : X → Y} {d : Y → ℂ}
    (hf : PrincipalChart f d) {x : X} {y : Y} (e : f x = y) :
    Bijective (hf.regular.dmapTo e) := by
  subst y
  constructor
  · intro D D' he
    exact jet_injective (hf.algHom_ext (by rw [← jet_dmapTo _ rfl, ← jet_dmapTo _ rfl, he]))
  · intro D
    have hu : IsUnit (D.jet hf.regular_d.coord) :=
      isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr (hf.ne_zero x))
    obtain ⟨ψ, hψ⟩ := hf.exists_algHom hu
    have hfst : (fstHom ℂ ℂ ℂ).comp ψ = point x := by
      apply hf.algHom_ext
      rw [AlgHom.comp_assoc, hψ, jet_fst]
      rfl
    obtain ⟨v, hv⟩ := exists_jet_eq ψ hfst
    exact ⟨v, jet_injective (by rw [jet_dmapTo, hv, hψ])⟩

/-! ## The affine line -/

namespace ZTangent

/-- Standard unit tangent at a point. -/
def unitDir (x : ℂ) : ZTangent x :=
  mk (((Polynomial.aeval x).toLinearMap.comp Polynomial.derivative).comp
    polyEquivCoords.symm.toLinearMap) (by
    intro f g
    simp [Polynomial.derivative_mul])

@[simp]
theorem unitDir_eval_poly (x : ℂ) (p : Polynomial ℂ) :
    (unitDir x).eval (fun t => p.eval t) = (Polynomial.derivative p).eval x := by
  have := toDual_apply (unitDir x) (polyEquivCoords p)
  change Polynomial.aeval x (Polynomial.derivative (polyEquivCoords.symm (polyEquivCoords p))) =
    (unitDir x).eval _ at this
  rw [show (polyEquivCoords p).val = fun t => p.eval t from funext (polyEquivCoords_apply p)] at this
  simpa using this.symm

@[simp]
theorem unitDir_eval_id (x : ℂ) : (unitDir x).eval id = 1 := by
  change (unitDir x).eval (fun t => t) = 1
  simpa using unitDir_eval_poly x Polynomial.X

def complexEquiv (x : ℂ) : ZTangent x ≃ₗ[ℂ] ℂ where
  __ := evalLinear id
  invFun c := c • unitDir x
  left_inv D := ext_complex (by simp [evalLinear_apply])
  right_inv c := by simp [evalLinear_apply]

theorem complexEquiv_apply {x : ℂ} (D : ZTangent x) : complexEquiv x D = D.eval id := rfl

theorem eq_smul_unitDir {x : ℂ} (D : ZTangent x) :
    D = D.eval id • unitDir x :=
  ((complexEquiv x).symm_apply_apply D).symm

theorem eval_poly {x : X} (D : ZTangent x) {f : X → ℂ} (hf : Regular f) (p : Polynomial ℂ) :
    D.eval (fun y => p.eval (f y)) = D.eval f * (Polynomial.derivative p).eval (f x) := by
  rw [← hf.dmapTo_eval rfl D (regular_id'.poly_eval p)]
  rw [eq_smul_unitDir (hf.dmapTo _ D), smul_eval, unitDir_eval_poly,
    hf.dmapTo_eval _ _ regular_id]
  rfl

theorem eval_pow {x : X} (D : ZTangent x) {f : X → ℂ} (hf : Regular f) (n : ℕ) :
    D.eval (fun y => f y ^ n) = D.eval f * (n * f x ^ (n - 1)) := by
  simpa [Polynomial.derivative_X_pow] using D.eval_poly hf (Polynomial.X ^ n)

theorem eval_zpow_at_one {x : X} (D : ZTangent x) {f : X → ℂˣ} (hf : Regular f)
    (hx : f x = 1) (i : ℤ) :
    D.eval (fun y => (f y : ℂ) ^ i) = D.eval (fun y => (f y : ℂ)) * i := by
  have hi : D.eval (fun y => ((f y)⁻¹ : ℂˣ)) = - D.eval (fun y => (f y : ℂ)) := by
    have h := D.eval_mul hf.units_val hf.inv.units_val
    simp only [Units.mul_inv, hx, inv_one, Units.val_one, mul_one, one_mul, eval_const] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  cases i with
  | ofNat n => simpa [hx] using D.eval_pow hf.units_val n
  | negSucc n =>
    have h := D.eval_pow hf.inv.units_val (n + 1)
    rw [hi, hx, neg_mul, ← mul_neg] at h
    simpa [zpow_negSucc] using h

@[simp]
theorem unitDir_eval_id' (x : ℂ) : (unitDir x).eval (fun t => t) = 1 := unitDir_eval_id x

section Vector

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem unitDir_deriv_line (x : ℂ) (y v : V) :
    (unitDir x).deriv (fun t => y + t • v) = v := by
  rw [deriv_add _ vRegular_const (vRegular_const.smul regular_id'),
    deriv_smul _ regular_id' vRegular_const]
  simp

theorem deriv_preimage_of_line {x : X} (v : V) {f : X → V} (hf : VRegular f)
    {p : ℂ → X} (hp : Regular p) (hx : p 0 = x) (he : ∀ t, f (p t) = f x + t • v) :
    ∃ D : ZTangent x, D.deriv f = v := by
  refine ⟨hp.dmapTo hx (unitDir 0), ?_⟩
  rw [dmapTo_deriv _ _ _ hf, deriv_congr _ he, unitDir_deriv_line]

theorem deriv_principal_bijective {p : X → Y} {d : Y → ℂ} (hp : PrincipalChart p d)
    {f : Y → V} (hf : VRegular f) (x : X) (hb : Bijective (derivMap (p x) f)) :
    Bijective (derivMap x (fun y => f (p y))) := by
  have he : (derivMap (p x) f).comp (hp.regular.dmap x) =
      derivMap x (fun y => f (p y)) := LinearMap.ext fun _ => dmapTo_deriv _ _ _ hf
  rw [← he]
  exact hb.comp (hp.dmapTo_bijective rfl)

end Vector

section

variable {m n : Type} [Finite m] [Finite n]

theorem deriv_pi_bijective (x : n → ℂ) : Bijective (derivMap x id) :=
  ⟨deriv_pi_injective x, fun v =>
    deriv_preimage_of_line v regular_id.vPi (p := fun t => x + t • v)
      (regular_const.add (regular_id'.smul regular_const)) (by simp) fun _ => rfl⟩

theorem deriv_matrix_bijective (x : Matrix m n ℂ) : Bijective (derivMap x id) :=
  ⟨deriv_matrix_injective x, fun v =>
    deriv_preimage_of_line v regular_id.vMatrix (p := fun t => x + t • v)
      (regular_const.add (regular_id'.smul regular_const)) (by simp) fun _ => rfl⟩

def piComplexEquiv (x : n → ℂ) : ZTangent x ≃ₗ[ℂ] (n → ℂ) :=
  .ofBijective _ (deriv_pi_bijective x)

theorem piComplexEquiv_apply {x : n → ℂ} (D : ZTangent x) :
    piComplexEquiv x D = D.deriv id := rfl

def matrixEquiv (x : Matrix m n ℂ) : ZTangent x ≃ₗ[ℂ] Matrix m n ℂ :=
  .ofBijective _ (deriv_matrix_bijective x)

theorem matrixEquiv_apply {x : Matrix m n ℂ} (D : ZTangent x) :
    matrixEquiv x D = D.deriv id := rfl

end

section

variable {n : Type} [Fintype n] [DecidableEq n]

theorem deriv_gl_bijective (x : GL n ℂ) : Bijective (derivMap x Units.val) :=
  deriv_principal_bijective principalChart_GL regular_id.vMatrix x (deriv_matrix_bijective _)

def glEquiv (x : GL n ℂ) : ZTangent x ≃ₗ[ℂ] Matrix n n ℂ :=
  .ofBijective _ (deriv_gl_bijective x)

theorem glEquiv_apply {x : GL n ℂ} (D : ZTangent x) :
    glEquiv x D = D.deriv Units.val := rfl

end

def unitsEquiv (x : ℂˣ) : ZTangent x ≃ₗ[ℂ] ℂ :=
  (LinearEquiv.ofBijective (regular_units_val.dmap x)
    (principalChart_units.dmapTo_bijective rfl)).trans (complexEquiv _)

theorem unitsEquiv_apply {x : ℂˣ} (D : ZTangent x) :
    unitsEquiv x D = D.eval Units.val :=
  regular_units_val.dmapTo_eval rfl _ regular_id

/-- Unit tangent vector at 1 of the multiplicative group. -/
def unitsDir : ZTangent (1 : ℂˣ) := (unitsEquiv _).symm 1

@[simp]
theorem unitsDir_eval : unitsDir.eval Units.val = 1 := by
  rw [← unitsEquiv_apply, unitsDir, LinearEquiv.apply_symm_apply]

@[simp]
theorem unitsDir_eval_zpow (i : ℤ) : unitsDir.eval (fun t => (t : ℂ) ^ i) = i := by
  rw [eval_zpow_at_one _ regular_id' rfl, unitsDir_eval, one_mul]

theorem eq_smul_unitsDir (D : ZTangent (1 : ℂˣ)) :
    D = D.eval Units.val • unitsDir :=
  (unitsEquiv 1).injective (by rw [unitsEquiv_apply, unitsEquiv_apply, smul_eval, unitsDir_eval, mul_one])

/-! ## Finite products -/

section

variable {ι : Type} {A : ι → Type} [∀ i, Preaffine (A i)]

def piMap (x : ∀ i, A i) : ZTangent x →ₗ[ℂ] ∀ i, ZTangent (x i) :=
  LinearMap.pi fun i => (regular_apply i).dmap x

section

variable [DecidableEq ι]

theorem regular_pi_update (x : ∀ i, A i) (i : ι) : Regular (update x i) := by
  apply regular_pi
  intro j
  by_cases h : j = i
  · subst j; simpa using regular_id' (X := A i)
  · simp_rw [update_of_ne h]
    exact regular_const

def piSingle (x : ∀ i, A i) (i : ι) : ZTangent (x i) →ₗ[ℂ] ZTangent x :=
  (regular_pi_update x i).dmapTo (update_eq_self i x)

@[simp]
theorem piMap_piSingle (x : ∀ i, A i) (i : ι) (D : ZTangent (x i)) :
    piMap x (piSingle x i D) = Pi.single i D := by
  funext j
  change (regular_apply j).dmap x ((regular_pi_update x i).dmapTo _ D) = _
  rw [Regular.dmapTo_dmapTo]
  by_cases h : j = i
  · subst j
    rw [Regular.dmapTo_of_id _ (fun y => update_self i y x), Pi.single_eq_same]
    rfl
  · rw [Regular.dmapTo_of_const _ (fun y => update_of_ne h y x), Pi.single_eq_of_ne h]
    rfl

end

theorem piMap_injective (x : ∀ i, A i) : Injective (piMap x) :=
  fun _ _ h => ext_pi (congrFun h)

theorem piMap_sum_piSingle [Fintype ι] [DecidableEq ι] (x : ∀ i, A i)
    (D : ∀ i, ZTangent (x i)) :
    piMap x (∑ i, piSingle x i (D i)) = D := by
  simp [LinearMap.sum_single_apply]

theorem sum_piSingle [Fintype ι] [DecidableEq ι] {x : ∀ i, A i} (D : ZTangent x) :
    ∑ i, piSingle x i (piMap x D i) = D :=
  piMap_injective _ (piMap_sum_piSingle _ _)

def piEquiv [Finite ι] (x : ∀ i, A i) : ZTangent x ≃ₗ[ℂ] ∀ i, ZTangent (x i) :=
  .ofBijective (piMap x) ⟨piMap_injective _, fun D => by
    classical
    let := Fintype.ofFinite ι
    exact ⟨_, piMap_sum_piSingle x D⟩⟩

theorem piEquiv_apply [Finite ι] {x : ∀ i, A i} (D : ZTangent x) (i : ι) :
    piEquiv x D i = (regular_apply i).dmap x D := rfl

end

end ZTangent

/-! ## Additive groups

Transport of the preaffine structure to the `Multiplicative` type synonym.
-/

section

open Multiplicative

instance : Preaffine (Multiplicative X) :=
  inferInstanceAs (Preaffine X)

instance [Affine X] : Affine (Multiplicative X) :=
  inferInstanceAs (Affine X)

instance [ZFiniteType X] : ZFiniteType (Multiplicative X) :=
  inferInstanceAs (ZFiniteType X)

instance [ZSeparated X] : ZSeparated (Multiplicative X) :=
  inferInstanceAs (ZSeparated X)

instance [Add X] [RegularAdd X] : RegularMul (Multiplicative X) where
  regular_mul := regular_add (X := X)

instance [Neg X] [RegularNeg X] : RegularInv (Multiplicative X) where
  regular_inv := regular_neg (X := X)

@[fun_prop]
theorem regular_ofAdd : Regular (ofAdd : X ≃ Multiplicative X) := regular_id (X := X)

@[fun_prop]
theorem regular_toAdd : Regular (toAdd : Multiplicative X ≃ X) := regular_id (X := X)

theorem zInducing_ofAdd : ZInducing (ofAdd : X ≃ Multiplicative X) := zInducing_id (X := X)

theorem zInducing_toAdd : ZInducing (toAdd : Multiplicative X ≃ X) := zInducing_id (X := X)

instance {Z : Type} [HasSigma Z] : HasSigma (Multiplicative Z) :=
  inferInstanceAs (HasSigma Z)

instance {Z : Type} [HasSigma Z] [Add Z] [TwistAdd Z] : TwistMul (Multiplicative Z) where
  twist_mul := twist_add (X := Z)

instance [HasSigma X] [RationalFrame X] : RationalFrame (Multiplicative X) :=
  inferInstanceAs (RationalFrame X)

@[simp]
theorem twist_ofAdd {Z : Type} [HasSigma Z] (σ : GalC) (x : Z) :
    twist σ (ofAdd x) = ofAdd (twist σ x) := rfl

theorem toAdd_twist {Z : Type} [HasSigma Z] (σ : GalC) (x : Multiplicative Z) :
    toAdd (twist σ x) = twist σ (toAdd x) := rfl

theorem zIrreducible_univ_additive :
    ZIrreducible (Set.univ : Set (Multiplicative ℂ)) := zIrreducible_univ_complex

namespace ZTangent

def additiveEquiv (x : Multiplicative ℂ) : ZTangent x ≃ₗ[ℂ] ℂ :=
  complexEquiv (toAdd x)

theorem additiveEquiv_apply {x : Multiplicative ℂ} (D : ZTangent x) :
    additiveEquiv x D = D.eval toAdd := rfl

/-- Unit tangent at the identity of the additive group. -/
def additiveDir : ZTangent (1 : Multiplicative ℂ) :=
  unitDir 0

@[simp]
theorem additiveDir_eval : additiveDir.eval toAdd = 1 := unitDir_eval_id 0

theorem eq_smul_additiveDir (D : ZTangent (1 : Multiplicative ℂ)) :
    D = D.eval toAdd • additiveDir :=
  @eq_smul_unitDir 0 D

end ZTangent

theorem zClosure_range_natCast : zClosure (Set.range (Nat.cast : ℕ → ℂ)) = Set.univ :=
  zClosure_eq_univ_of_infinite <| Set.infinite_range_of_injective Nat.cast_injective

theorem Regular.ext_of_nat [ZSeparated X] {f g : ℂ → X}
    (hf : Regular f) (hg : Regular g) (h : ∀ n : ℕ, f n = g n) : f = g :=
  hf.ext_of_dense hg zClosure_range_natCast (by rintro _ ⟨n, rfl⟩; exact h n)

theorem VRegular.ext_of_nat {V : Type*} [AddCommGroup V] [Module ℂ V] {f g : ℂ → V}
    (hf : VRegular f) (hg : VRegular g) (h : ∀ n : ℕ, f n = g n) : f = g :=
  funext fun t => ext_by_dual fun l =>
    congrFun ((hf l).ext_of_nat (hg l) fun n => congrArg l (h n)) t

theorem ofAdd_natCast (n : ℕ) : ofAdd (n : ℂ) = ofAdd 1 ^ n :=
  congrArg ofAdd (nsmul_one n).symm

theorem additive_hom_ext [Monoid X] [ZSeparated X] {f g : Multiplicative ℂ →* X}
    (hf : Regular f) (hg : Regular g) (h : f (ofAdd 1) = g (ofAdd 1)) : f = g := by
  have he := (hf.comp' regular_ofAdd).ext_of_nat (hg.comp' regular_ofAdd)
    (fun n => by rw [ofAdd_natCast, map_pow, map_pow, h])
  exact MonoidHom.ext fun t => congrFun he (toAdd t)

theorem Regular.mapsTo_of_nat {s : Set X} (hs : ZClosed s) {f : ℂ → X} (hf : Regular f)
    (h : ∀ n : ℕ, f n ∈ s) (t : ℂ) : f t ∈ s :=
  show t ∈ f ⁻¹' s from
    zClosure_minimal (s := Set.range (Nat.cast : ℕ → ℂ))
      (Set.range_subset_iff.mpr h) (hs.preimage hf)
      (by rw [zClosure_range_natCast]; trivial)

theorem additive_hom_mem_of_one [Group X] {f : Multiplicative ℂ →* X}
    (hf : Regular f) {G : Subgroup X} (hG : ZClosed (G : Set X))
    (h : f (ofAdd 1) ∈ G) (t : Multiplicative ℂ) :
    f t ∈ G :=
  (hf.comp' regular_ofAdd).mapsTo_of_nat hG
    (fun n => by rw [ofAdd_natCast, map_pow]; exact G.pow_mem h n) (toAdd t)

theorem Regular.const_of_ne_zero {f : ℂ → ℂ} (hf : Regular f) (hn : ∀ x, f x ≠ 0)
    (x y : ℂ) : f x = f y := by
  obtain ⟨p, hp⟩ := regular_complex_iff.mp hf
  have hd : p.degree ≤ 0 := by
    by_contra! h
    obtain ⟨z, hz⟩ := Complex.exists_root h
    exact hn z ((hp z).symm.trans hz)
  rw [← hp, ← hp, Polynomial.eq_C_of_degree_le_zero hd, Polynomial.eval_C, Polynomial.eval_C]

theorem additive_char_eq_one (χ : Multiplicative ℂ →* ℂˣ) (h : Regular χ) :
    χ = 1 :=
  MonoidHom.ext fun t => Units.ext <|
    ((h.units_val.comp regular_ofAdd).const_of_ne_zero
      (fun _ => (χ _).ne_zero) (toAdd t) 0).trans (congrArg Units.val (map_one χ))

end

section

variable [AddCommGroup X] [Module ℂ X] [RegularSMul ℂ X]

/-- A closed additive subgroup of a vector space is a vector subspace. -/
def ZClosed.toSubmodule {S : AddSubgroup X} (h : ZClosed (S : Set X)) :
    Submodule ℂ X where
  __ := S
  smul_mem' c x hx :=
    (regular_id'.smul (regular_const (y := x))).mapsTo_of_nat h (fun n => by
      rw [Nat.cast_smul_eq_nsmul]
      exact S.nsmul_mem hx n) c

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem VRegular.map_smul (f : X →+ V) (hf : VRegular f)
    (c : ℂ) (x : X) : f (c • x) = c • f x :=
  congrFun ((hf.comp (regular_id'.smul (regular_const (y := x)))).ext_of_nat
    ((vRegular_const (v := f x)).smul regular_id')
    (fun n => by rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul])) c

/-- A regular additive homomorphism is linear. -/
def VRegular.toLinearMap (f : X →+ V) (hf : VRegular f) : X →ₗ[ℂ] V where
  __ := f
  map_smul' := hf.map_smul f

end

/-! ## Change of scalars -/

/-- Regularity twisted by a field automorphism. -/
def SigmaRegular (σ : GalC) (f : X → Y) : Prop :=
  ∀ ⦃p : Y → ℂ⦄, Regular p → Regular fun x => σ.symm (p (f x))

theorem Regular.sigmaRegular {f : X → Y} (hf : Regular f) :
    SigmaRegular (.refl _) f :=
  fun _ hp => hp.comp hf

theorem sigmaRegular_twist [HasSigma X] [RationalFrame X] (σ : GalC) :
    SigmaRegular σ (twist σ : X → X) :=
  fun _ hp => hp.conjugate_scalar σ.symm

theorem sigmaRegular_twistOn [HasSigma X] [RationalFrame X] (σ : GalC)
    {s t : Set X} (h : Set.MapsTo (twist σ) s t) :
    SigmaRegular σ (fun x : s => (⟨_, h x.prop⟩ : t)) :=
  fun _ hp => hp.conjugate_on σ.symm h

namespace SigmaRegular

open ZTangent

variable {σ τ : GalC} {f : X → Y} {x : X} {y : Y} {Z : Type} [Preaffine Z]

theorem comp (hf : SigmaRegular σ f) {g : Z → X} (hg : SigmaRegular τ g) :
    SigmaRegular (τ.trans σ) (fun z => f (g z)) :=
  fun _ hp => hg (hf hp)

/-- Tangent map twisted by a field automorphism. -/
def dmapTo (hf : SigmaRegular σ f) (e : f x = y) :
    ZTangent x →ₛₗ[σ.toRingHom] ZTangent y where
  toFun D := ZTangent.mk {
    toFun p := σ (D.eval fun z => σ.symm (p.val (f z)))
    map_add' p q := by
      change σ (D.eval fun z => σ.symm (p.val (f z) + q.val (f z))) = _
      simp only [map_add]
      rw [D.eval_add (hf (regular_coord p)) (hf (regular_coord q)), map_add]
    map_smul' c p := by
      change σ (D.eval fun z => σ.symm (c * p.val (f z))) = c * _
      simp only [map_mul, eval_const_mul, RingEquiv.apply_symm_apply]
  } (by
    intro p q
    change σ (D.eval fun z => σ.symm (p.val (f z) * q.val (f z))) = _
    simp_rw [map_mul]
    rw [D.eval_mul (hf (regular_coord p)) (hf (regular_coord q))]
    simp only [map_add, map_mul, RingEquiv.apply_symm_apply, e]
    rfl)
  map_add' D D' := toDual_injective <| LinearMap.ext fun p => by
    change σ ((D + D').eval _) = _
    rw [add_eval, map_add]
    rfl
  map_smul' c D := toDual_injective <| LinearMap.ext fun p => by
    change σ ((c • D).eval _) = _
    rw [smul_eval, map_mul]
    rfl

theorem dmapTo_eval (hf : SigmaRegular σ f) (e : f x = y) (D : ZTangent x)
    {p : Y → ℂ} (hp : Regular p) :
    (hf.dmapTo e D).eval p = σ (D.eval fun z => σ.symm (p (f z))) := by
  rw [eval_eq _ hp.mem_coords]
  rfl

theorem dmapTo_eval_of_eq (hf : SigmaRegular σ f) (e : f x = y) (D : ZTangent x)
    {p : Y → ℂ} (hp : Regular p) {q : X → ℂ} (he : ∀ z, p (f z) = σ (q z)) :
    (hf.dmapTo e D).eval p = σ (D.eval q) := by
  rw [dmapTo_eval _ _ _ hp]
  simp_rw [he, RingEquiv.symm_apply_apply]

theorem dmapTo_leftInverse (hf : SigmaRegular σ f) {g : Y → X}
    (hg : SigmaRegular σ.symm g) (e : f x = y) (e' : g y = x)
    (he : LeftInverse g f) :
    LeftInverse (hg.dmapTo e') (hf.dmapTo e) := by
  intro D
  ext p hp
  rw [dmapTo_eval _ _ _ hp, dmapTo_eval_of_eq _ _ _ (hg hp) (q := p),
    RingEquiv.symm_apply_apply]
  exact fun z => by rw [he z]; rfl

theorem dmapTo_square {W : Type} [Preaffine W]
    {g : Z → W} {p : X → Z} {q : Y → W} {z : Z} {w : W}
    (hf : SigmaRegular σ f) (hg : SigmaRegular σ g) (hp : Regular p) (hq : Regular q)
    (he : ∀ t, g (p t) = q (f t))
    (a : f x = y) (b : g z = w) (c : p x = z) (d : q y = w) (D : ZTangent x) :
    hg.dmapTo b (hp.dmapTo c D) = hq.dmapTo d (hf.dmapTo a D) := by
  ext r hr
  rw [dmapTo_eval _ _ _ hr, hq.dmapTo_eval _ _ hr, hp.dmapTo_eval _ _ (hg hr),
    dmapTo_eval _ _ _ (hr.comp' hq)]
  simp_rw [he]

theorem deriv_matrix {m n : Type} [Finite m] [Finite n] (hf : SigmaRegular σ f)
    (e : f x = y) (D : ZTangent x) {p : Y → Matrix m n ℂ} {q : X → Matrix m n ℂ}
    (hp : Regular p) (hq : Regular q) (he : ∀ z, p (f z) = twist σ (q z)) :
    (hf.dmapTo e D).deriv p = twist σ (D.deriv q) := by
  ext i j
  rw [deriv_matrix_apply _ hp, twist_matrix_apply, twist_complex, deriv_matrix_apply _ hq]
  exact hf.dmapTo_eval_of_eq _ _ (hp.matrix_apply i j) fun z =>
    congrArg (fun a : Matrix m n ℂ => a i j) (he z)

end SigmaRegular

open ZTangent

theorem twist_unitDir (σ : GalC) (x : ℂ) :
    (sigmaRegular_twist σ).dmapTo rfl (unitDir x) = unitDir (twist σ x) := by
  apply ext_complex
  rw [(sigmaRegular_twist σ).dmapTo_eval_of_eq _ _ regular_id (q := id) (fun _ => rfl)]
  simp

theorem twist_unitsDir (σ : GalC) :
    (sigmaRegular_twist σ).dmapTo (twist_one σ) unitsDir = unitsDir := by
  apply (unitsEquiv 1).injective
  rw [unitsEquiv_apply, unitsEquiv_apply,
    (sigmaRegular_twist σ).dmapTo_eval_of_eq _ _ regular_units_val (q := Units.val) (fun _ => rfl)]
  simp

theorem twist_additiveDir (σ : GalC) :
    (sigmaRegular_twist σ).dmapTo (twist_one σ) additiveDir = additiveDir := by
  apply (additiveEquiv 1).injective
  rw [additiveEquiv_apply, additiveEquiv_apply,
    (sigmaRegular_twist σ).dmapTo_eval_of_eq _ _ regular_toAdd (q := Multiplicative.toAdd) (fun _ => rfl)]
  simp

end OAI.NumberTheory.Transcendence.Groups
