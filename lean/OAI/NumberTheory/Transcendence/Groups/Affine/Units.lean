module
public import OAI.NumberTheory.Transcendence.Groups.Affine.Topology
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Principal charts and units

We describe principal open immersions in the preaffine model.
On such spaces one can clear denominators; they carry the expected
subspace topology. This applies in particular to `ℂˣ` and `GL`.

For `ℂˣ` we give an identification of coordinates with Laurent polynomials.
We also show a nowhere-zero regular function on `ℂˣ` has the form `c*x^n`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set

variable {X Y : Type} [Preaffine X] [Preaffine Y]

/-- A principal chart has as coordinates those from the ambient
and the inverse of the function defining the principal open. -/
structure PrincipalChart (f : X → Y) (d : Y → ℂ) : Prop where
  regular_d : Regular d
  inducing : ZInducing (fun x => (f x, (d (f x))⁻¹))
  range : Set.range f = {y | d y ≠ 0}
  injective : Function.Injective f

namespace PrincipalChart

variable {f : X → Y} {d : Y → ℂ}

theorem regular (h : PrincipalChart f d) : Regular f := h.inducing.regular.fst

theorem regular_inv (h : PrincipalChart f d) :
    Regular (fun x => (d (f x))⁻¹) :=
  h.inducing.regular.snd

theorem ne_zero (h : PrincipalChart f d) (x : X) : d (f x) ≠ 0 :=
  show f x ∈ {y | d y ≠ 0} by rw [← h.range]; exact mem_range_self x

/-- Test on generators of the principal chart. -/
theorem coords_le (h : PrincipalChart f d) {A : Subalgebra ℂ (X → ℂ)}
    (h₁ : ∀ g ∈ coords Y, g ∘ f ∈ A)
    (h₂ : (fun x => (d (f x))⁻¹) ∈ A) :
    coords X ≤ A := by
  rw [h.inducing]
  refine Subalgebra.map_le.mpr (sup_le (Subalgebra.map_le.mpr fun _ hg => h₁ _ hg) ?_)
  refine Subalgebra.map_le.mpr (Algebra.adjoin_le ?_)
  rintro _ rfl
  exact h₂

/-- Clear denominators on a principal chart. -/
theorem exists_mul_pow (h : PrincipalChart f d) {g : X → ℂ} (hg : Regular g) :
    ∃ (p : Y → ℂ) (n : ℕ), Regular p ∧ ∀ x, g x * d (f x) ^ n = p (f x) := by
  let A : Subalgebra ℂ (X → ℂ) :=
    { carrier := {g | ∃ (p : Y → ℂ) (n : ℕ), Regular p ∧ ∀ x, g x * d (f x) ^ n = p (f x)}
      algebraMap_mem' := fun c => ⟨_, 0, regular_const (y := c), by intro x; rw [pow_zero, mul_one]; rfl⟩
      add_mem' := by
        rintro a b ⟨p, n, hp, he⟩ ⟨q, m, hq, he'⟩
        refine ⟨_, n+m, (hp.mul (h.regular_d.pow m)).add (hq.mul (h.regular_d.pow n)), ?_⟩
        intro x
        rw [Pi.add_apply, ← he, ← he', pow_add]
        ring
      mul_mem' := by
        rintro a b ⟨p, n, hp, he⟩ ⟨q, m, hq, he'⟩
        refine ⟨_, n+m, hp.mul hq, ?_⟩
        intro x
        rw [Pi.mul_apply, ← he, ← he', pow_add]
        ring }
  refine h.coords_le (A := A) ?_ ?_ hg.mem_coords
  · exact fun a ha => ⟨a, 0, regular_iff.mpr ha, by simp⟩
  · exact ⟨_, 1, regular_const (y := 1), fun x => by rw [pow_one, inv_mul_cancel₀ (h.ne_zero x)]⟩

section

open Topology TopologicalSpace

attribute [local instance high] zariski

theorem isOpenEmbedding (h : PrincipalChart f d) : IsOpenEmbedding f := by
  have hi : IsInducing f := by
    refine ⟨le_antisymm (continuous_iff_le_induced.mp h.regular.continuous)
      (le_generateFrom ?_)⟩
    rintro _ ⟨g, rfl⟩
    obtain ⟨p, n, hp, he⟩ := h.exists_mul_pow (regular_coord g)
    refine ⟨_, hp.zOpen_ne_zero, Set.ext fun x => ?_⟩
    change p (f x) ≠ 0 ↔ _
    rw [← he, mul_ne_zero_iff, and_iff_left (pow_ne_zero _ (h.ne_zero x))]
    rfl
  refine ⟨⟨hi, h.injective⟩, ?_⟩
  rw [h.range]
  exact h.regular_d.zOpen_ne_zero

theorem zIrreducible_univ [Nonempty X] (h : PrincipalChart f d)
    (hi : ZIrreducible (univ : Set Y)) : ZIrreducible (univ : Set X) :=
  hi.isIrreducible.preimage h.isOpenEmbedding (by rw [univ_inter]; exact range_nonempty f)

theorem zClosure_eq (h : PrincipalChart f d) (s : Set X) :
    zClosure s = f ⁻¹' zClosure (f '' s) :=
  h.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image _

end

end PrincipalChart

/-- Standard realization of the principal chart of a regular function. -/
def rabinowitsch (d : Y → ℂ) : Set (Y × ℂ) := {p | d p.1 * p.2 = 1}

theorem Regular.zClosed_rabinowitsch {d : Y → ℂ} (hd : Regular d) :
    ZClosed (rabinowitsch d) :=
  ((hd.comp regular_fst).mul regular_snd).zClosed_eq regular_const

theorem Regular.principalChart {d : Y → ℂ} (hd : Regular d) :
    PrincipalChart (fun x : rabinowitsch d => x.val.1) d := by
  have h (x : rabinowitsch d) : (d x.val.1)⁻¹ = x.val.2 :=
    inv_eq_of_mul_eq_one_right x.prop
  refine ⟨hd, ?_, Set.ext fun y => ?_, ?_⟩
  · simp_rw [h]
    exact zInducing_subtype_val
  · constructor
    · rintro ⟨x, rfl⟩
      exact left_ne_zero_of_mul (ne_zero_of_eq_one x.prop)
    · exact fun hy => ⟨⟨(y, (d y)⁻¹), mul_inv_cancel₀ hy⟩, rfl⟩
  · exact fun x y e => Subtype.ext (Prod.ext e (by rw [← h, ← h, e]))

theorem PrincipalChart.range_pair {d : Y → ℂ} {f : X → Y}
    (h : PrincipalChart f d) :
    Set.range (fun x => (f x, (d (f x))⁻¹)) = rabinowitsch d := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact mul_inv_cancel₀ (h.ne_zero x)
  · rcases p with ⟨y, z⟩
    intro hp
    obtain ⟨x, rfl⟩ : y ∈ Set.range f := by
      rw [h.range]
      exact left_ne_zero_of_mul (ne_zero_of_eq_one hp)
    exact ⟨x, Prod.ext rfl (inv_eq_of_mul_eq_one_right hp)⟩

theorem PrincipalChart.affine [Affine Y] {d : Y → ℂ} {f : X → Y}
    (h : PrincipalChart f d) : Affine X :=
  h.inducing.affine (fun _ _ e => h.injective (congrArg Prod.fst e))
    (by rw [h.range_pair]; exact h.regular_d.zClosed_rabinowitsch)

/-! ## Units and general linear groups -/

theorem principalChart_units : PrincipalChart (Units.val : ℂˣ → ℂ) id := by
  refine ⟨regular_id, ?_, Set.ext fun x => isUnit_iff_ne_zero, Units.val_injective⟩
  simpa only [id_eq, Units.val_inv_eq_inv_val] using (zInducing_units (Y := ℂ))

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

theorem regular_inv_det_gl : Regular (fun g : GL n ℂ => g.val.det⁻¹) := by
  simpa only [id_eq, GeneralLinearGroup.val_det_apply, Units.val_inv_eq_inv_val] using
    (regular_id (X := GL n ℂ)).gl_det.inv.units_val

theorem principalChart_GL : PrincipalChart (Units.val : GL n ℂ → _) Matrix.det := by
  refine ⟨regular_id.matrix_det, ?_, Set.ext fun x =>
    (Matrix.isUnit_iff_isUnit_det x).trans isUnit_iff_ne_zero, Units.val_injective⟩
  refine zInducing_units.of_factors (regular_units_val.prodMk regular_inv_det_gl)
    (regular_fst.prodMk (regular_snd.smul regular_fst.matrix_adjugate)) ?_
  intro g
  rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv]

theorem zIrreducible_univ_units : ZIrreducible (univ : Set ℂˣ) :=
  principalChart_units.zIrreducible_univ zIrreducible_univ_complex

theorem zIrreducible_univ_GL : ZIrreducible (univ : Set (GL n ℂ)) :=
  principalChart_GL.zIrreducible_univ zIrreducible_univ_matrix

theorem zClosure_eq_univ_of_infinite {s : Set ℂ} (hs : s.Infinite) :
    zClosure s = univ := by
  refine eq_univ_of_forall fun x => mem_zClosure_iff_regular.mpr fun f hf h => ?_
  obtain ⟨p, hp⟩ := regular_complex_iff.mp hf
  have hz := p.eq_zero_of_infinite_isRoot (hs.mono fun y hy => (hp y).trans (h y hy))
  rw [← hp, hz, Polynomial.eval_zero]

theorem zClosure_eq_univ_of_infinite_units {s : Set ℂˣ} (hs : s.Infinite) :
    zClosure s = univ := by
  rw [principalChart_units.zClosure_eq,
    zClosure_eq_univ_of_infinite (hs.image Units.val_injective.injOn), preimage_univ]

/-! ## Coordinates of Gm -/

theorem Regular.exists_polynomial_units {f : ℂˣ → ℂ} (hf : Regular f) :
    ∃ (p : Polynomial ℂ) (n : ℕ), ∀ x : ℂˣ, f x * x.val ^ n = p.eval x.val := by
  obtain ⟨g, n, hg, h⟩ := principalChart_units.exists_mul_pow hf
  obtain ⟨p, hp⟩ := regular_complex_iff.mp hg
  exact ⟨p, n, fun x => (h x).trans (hp _).symm⟩

open LaurentPolynomial

/-- Evaluation of a Laurent polynomial. -/
def laurentEval (x : ℂˣ) : LaurentPolynomial ℂ →ₐ[ℂ] ℂ where
  __ := eval₂ (.id _) x
  commutes' c := by
    rw [← C_eq_algebraMap]
    exact eval₂_C (.id _) _ _

@[simp] theorem laurentEval_C (x : ℂˣ) (c : ℂ) : laurentEval x (C c) = c :=
  eval₂_C _ _ _

@[simp] theorem laurentEval_T (x : ℂˣ) (k : ℤ) :
    laurentEval x (T k) = x.val ^ k :=
  (eval₂_T _ _ _).trans (Units.val_zpow_eq_zpow_val x k)

@[simp] theorem laurentEval_toLaurent (x : ℂˣ) (p : Polynomial ℂ) :
    laurentEval x (Polynomial.toLaurent p) = p.eval x.val :=
  eval₂_toLaurent _ _ _

@[fun_prop] theorem Regular.laurentEval {f : X → ℂˣ} (hf : Regular f)
    (p : LaurentPolynomial ℂ) :
    Regular (fun x => laurentEval (f x) p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | C_mul_T k c =>
    simp only [map_mul, laurentEval_C, laurentEval_T, ← Units.val_zpow_eq_zpow_val]
    exact regular_const.mul (hf.zpow k).units_val

theorem regular_units_complex_iff {f : ℂˣ → ℂ} :
    Regular f ↔ ∃ p : LaurentPolynomial ℂ, ∀ x, laurentEval x p = f x := by
  constructor
  · intro hf
    obtain ⟨p, n, hp⟩ := hf.exists_polynomial_units
    refine ⟨Polynomial.toLaurent p * T (-(n : ℤ)), fun x => ?_⟩
    rw [map_mul, laurentEval_toLaurent, laurentEval_T, ← hp, zpow_neg, zpow_natCast,
      mul_inv_cancel_right₀ (pow_ne_zero _ x.ne_zero)]
  · rintro ⟨p, h⟩
    exact (regular_id.laurentEval p).congr h

theorem infinite_complex_units : Infinite ℂˣ := by
  rw [← infinite_range_iff Units.val_injective, principalChart_units.range]
  exact (finite_singleton (0 : ℂ)).infinite_compl

theorem laurent_eq_zero_of_forall_eval {p : LaurentPolynomial ℂ}
    (hp : ∀ x, laurentEval x p = 0) : p = 0 := by
  obtain ⟨n, q, h⟩ := exists_T_pow p
  have hq : q = 0 := by
    apply q.eq_zero_of_infinite_isRoot
    have := infinite_complex_units
    refine (infinite_range_of_injective (f := Units.val) Units.val_injective).mono ?_
    rintro _ ⟨x, rfl⟩
    change q.eval x.val = 0
    rw [← laurentEval_toLaurent x, h, map_mul, hp, zero_mul]
  apply (isUnit_T (R := ℂ) n).mul_right_cancel
  rw [← h, hq, map_zero, zero_mul]

/-- Coordinates of Gm are precisely Laurent polynomials. -/
def laurentEquivCoords : LaurentPolynomial ℂ ≃ₐ[ℂ] coords ℂˣ :=
  AlgEquiv.ofBijective
    ((AlgHom.pi laurentEval).codRestrict (coords ℂˣ) fun p =>
      (regular_id.laurentEval p).mem_coords)
    ⟨(injective_iff_map_eq_zero _).mpr fun _ h =>
      laurent_eq_zero_of_forall_eval (congrFun (congrArg Subtype.val h)),
      fun f => by
        obtain ⟨p, hp⟩ := regular_units_complex_iff.mp (regular_coord f)
        exact ⟨p, Subtype.ext (funext hp)⟩⟩

@[simp] theorem laurentEquivCoords_apply (p : LaurentPolynomial ℂ) (x : ℂˣ) :
    (laurentEquivCoords p).val x = laurentEval x p := rfl

@[simp] theorem laurentEval_equiv_symm (f : coords ℂˣ) (x : ℂˣ) :
    laurentEval x (laurentEquivCoords.symm f) = f.val x := by
  rw [← laurentEquivCoords_apply, AlgEquiv.apply_symm_apply]

/-- A regular function on Gm without zero is a constant times a character. -/
theorem Regular.exists_const_mul_zpow {f : ℂˣ → ℂ} (hf : Regular f) (h : ∀ x, f x ≠ 0) :
    ∃ (c : ℂ) (k : ℤ), ∀ x : ℂˣ, f x = c * x.val ^ k := by
  obtain ⟨p, n, hp⟩ := hf.exists_polynomial_units
  have hz (x : ℂˣ) : p.eval x.val ≠ 0 :=
    (hp x) ▸ mul_ne_zero (h x) (pow_ne_zero n x.ne_zero)
  have hmap : p.roots.map (fun a => Polynomial.X - Polynomial.C a) =
      p.roots.map (fun _ => Polynomial.X) := by
    refine Multiset.map_congr rfl fun a ha => ?_
    have : a = 0 := of_not_not fun hn =>
      hz (Units.mk0 a hn) (Polynomial.isRoot_of_mem_roots ha)
    rw [this, map_zero, sub_zero]
  have e := (IsAlgClosed.splits p).eq_prod_roots
  rw [hmap, Multiset.map_const', Multiset.prod_replicate] at e
  refine ⟨p.leadingCoeff, (p.roots.card : ℤ) - n, fun x => ?_⟩
  rw [zpow_sub₀ x.ne_zero, zpow_natCast, zpow_natCast, ← mul_div_assoc,
    eq_div_iff (pow_ne_zero _ x.ne_zero), hp]
  exact (congrArg (Polynomial.eval x.val) e).trans (by simp)

/-- A regular function on Gm without zero and normalized at one is a character. -/
theorem Regular.exists_zpow {f : ℂˣ → ℂ} (hf : Regular f) (h : ∀ x, f x ≠ 0)
    (h1 : f 1 = 1) :
    ∃ k : ℤ, ∀ x : ℂˣ, f x = x.val ^ k := by
  obtain ⟨c, k, e⟩ := hf.exists_const_mul_zpow h
  have : c = 1 := by simpa [h1] using (e 1).symm
  exact ⟨k, fun x => by rw [e, this, one_mul]⟩

theorem Regular.exists_zpow_units {f : ℂˣ → ℂˣ} (hf : Regular f) (h1 : f 1 = 1) :
    ∃ k : ℤ, ∀ x, f x = x ^ k := by
  obtain ⟨k, hk⟩ := hf.units_val.exists_zpow (fun x => (f x).ne_zero) (by simp [h1])
  exact ⟨k, fun x => Units.ext ((hk x).trans (Units.val_zpow_eq_zpow_val _ _).symm)⟩

/-! ## Localization property of principal charts -/

/-- The algebra structure along a regular map. -/
@[implicit_reducible] def Regular.pullAlgebra {f : X → Y} (hf : Regular f) :
    Algebra (coords Y) (coords X) :=
  hf.pull.toRingHom.toAlgebra

theorem Regular.pullAlgebra_tower {f : X → Y} (hf : Regular f) :
    letI := hf.pullAlgebra; IsScalarTower ℂ (coords Y) (coords X) := by
  let := hf.pullAlgebra
  exact IsScalarTower.of_algebraMap_eq fun c => (hf.pull.commutes c).symm

namespace PrincipalChart

variable {f : X → Y} {d : Y → ℂ}

theorem isUnit_pull (h : PrincipalChart f d) :
    IsUnit (h.regular.pull h.regular_d.coord) :=
  IsUnit.of_mul_eq_one h.regular_inv.coord
    (Subtype.ext (funext fun x => mul_inv_cancel₀ (h.ne_zero x)))

/-- Coordinates of the principal chart are the localization. -/
theorem isLocalization (h : PrincipalChart f d) :
    letI := h.regular.pullAlgebra; IsLocalization.Away h.regular_d.coord (coords X) := by
  let := h.regular.pullAlgebra
  refine IsLocalization.Away.mk _ h.isUnit_pull (fun g => ?_) ?_
  · obtain ⟨p, n, hp, he⟩ := h.exists_mul_pow (regular_coord g)
    exact ⟨n, hp.coord, Subtype.ext (funext he)⟩
  · intro a b he
    refine ⟨1, ?_⟩
    rw [pow_one]
    refine Subtype.ext (funext fun y => ?_)
    change d y * a.val y = d y * b.val y
    by_cases hy : d y = 0
    · simp only [hy, zero_mul]
    · obtain ⟨x, rfl⟩ : y ∈ Set.range f := by rwa [h.range]
      exact congrArg (_ * ·) (congrFun (congrArg Subtype.val he) x)

variable {A : Type*} [CommSemiring A] [Algebra ℂ A]

theorem algHom_ext (h : PrincipalChart f d) {φ ψ : coords X →ₐ[ℂ] A}
    (he : φ.comp h.regular.pull = ψ.comp h.regular.pull) : φ = ψ := by
  let := h.regular.pullAlgebra
  have := h.regular.pullAlgebra_tower
  have := h.isLocalization
  exact IsLocalization.algHom_ext (Submonoid.powers h.regular_d.coord) he

theorem exists_algHom (h : PrincipalChart f d) {φ : coords Y →ₐ[ℂ] A}
    (hu : IsUnit (φ h.regular_d.coord)) :
    ∃ ψ : coords X →ₐ[ℂ] A, ψ.comp h.regular.pull = φ := by
  let := h.regular.pullAlgebra
  have := h.regular.pullAlgebra_tower
  have := h.isLocalization
  have H : ∀ y : Submonoid.powers h.regular_d.coord, IsUnit (φ y.val) := by
    rintro ⟨_, n, rfl⟩
    change IsUnit (φ (_ ^ n))
    rw [map_pow]
    exact hu.pow _
  refine ⟨IsLocalization.liftAlgHom H, AlgHom.ext fun x => ?_⟩
  change IsLocalization.liftAlgHom H (algebraMap _ (coords X) x) = φ x
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

end PrincipalChart

end OAI.NumberTheory.Transcendence.Groups
