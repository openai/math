module

public import OAI.NumberTheory.Transcendence.Curves.Cover.Splitting
public import OAI.NumberTheory.Transcendence.Curves.Cover.FrameDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic
public import Mathlib.Algebra.Polynomial.Taylor
import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Puiseux

/-!
# Formal branches near a point (or infinity) on a finite cover

* `Line.coord x e` is $x+X^e$ for a finite center, $X^{-e}$ for infinity.
* `L.subst ι x e` evaluates the line at that coordinate, giving Laurent series.
* `A.Branch ι x e` is a point on the finite cover above that coordinate;
  evaluate as `p.val a`.
* `A.Unwinds ι x e` says we have as many such points as possible.
  `A.exists_unwinds ι x` over an algebraically closed field in characteristic 0,
  for some positive ramification index, follows from Puiseux.

This file also computes coefficients and orders of polynomials under substitution.
We then combine local tests for elements of A:
* `reg_of_branch` and `Branch.hasOrder_some`: regularity (integrality over the
  polynomial ring) iff all branches over finite points are bounded. It is enough to check
  unwinding branches over the zeros of d.
* `mem_W_iff_charpoly`: the pole-order filtration is exactly characterized by
  degree bounds for characteristic polynomial coefficients.
  `A.chi a i` is the i-th coefficient as a polynomial (for regular a).
* `Unwinds.initial`: when all branches above a fixed point have order ≥n, their
  n-th coefficients are roots of a monic polynomial with coefficients read from
  the characteristic polynomial.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open LaurentSeries HahnSeries
open Polynomial hiding C expand

variable {k K F : Type} [Field k] [Field K] [Field F]

namespace Line

/-- None = infinity. -/
def coord (x : Option K) (e : ℕ+) : K⸨X⸩ :=
  match x with
  | none => single (-(e : ℤ)) 1
  | some y => C y + single (e : ℤ) 1

variable (x : Option K) (e : ℕ+)

@[simp] theorem coord_none :
    coord (none : Option K) e = single (-(e : ℤ)) 1 := rfl

@[simp] theorem coord_some (y : K) :
    coord (some y) e = C y + single (e : ℤ) 1 := rfl

theorem expand_coord (d : ℕ+) :
    expand d (coord x e) = coord x (d*e) := by
  cases x <;> simp

theorem mapHom_coord (f : K →+* F) :
    mapHom f (coord x e) = coord (x.map f) e := by
  cases x <;> simp

theorem rescale_coord (u : Kˣ) (hu : u ^ (e : ℕ) = 1) :
    rescale u (coord x e) = coord x e := by
  cases x <;> simp [hu]

theorem eval₂_single_eq (f : K[X]) (n : ℤ) :
    f.eval₂ C (single n 1) =
      ∑ i ∈ Finset.range (f.natDegree + 1), single ((i : ℤ)*n) (f.coeff i) := by
  simp [eval₂_eq_sum_range, single_pow, C_apply, single_mul_single]

theorem coeff_eval₂_single (f : K[X]) {n : ℤ} (hn : n ≠ 0) (m : ℕ) :
    (f.eval₂ C (single n 1)).coeff ((m : ℤ)*n) = f.coeff m := by
  rw [eval₂_single_eq]
  simp [coeff_single, mul_left_inj' hn]
  exact fun h => (coeff_eq_zero_of_natDegree_lt h).symm

theorem coeff_eval₂_single_ne (f : K[X]) {n j : ℤ} (h : ∀ m : ℕ, j ≠ (m : ℤ)*n) :
    (f.eval₂ C (single n 1)).coeff j = 0 := by
  simp [eval₂_single_eq, h]

theorem ne_zero_eval₂_single {f : K[X]} (hf : f ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    f.eval₂ C (single n 1) ≠ 0 := by
  intro h
  exact hf (Polynomial.ext fun m => by rw [← coeff_eval₂_single f hn m, h]; simp)
variable (ι : k →+* K)

theorem eval₂_coord_some (f : k[X]) (y : K) :
    f.eval₂ (C.comp ι) (coord (some y) e) =
      (taylor y (f.map ι)).eval₂ C (single (e : ℤ) 1) := by
  rw [← eval₂_map, taylor_apply, eval₂_comp]
  simp [add_comm]

theorem eval₂_coord_ne {f : k[X]} (hf : f ≠ 0) :
    f.eval₂ (C.comp ι) (coord x e) ≠ 0 := by
  have hf' := Polynomial.map_ne_zero (f := ι) hf
  cases x with
  | none => rw [← eval₂_map]; exact ne_zero_eval₂_single hf' (neg_ne_zero.mpr (by positivity))
  | some y =>
    rw [eval₂_coord_some]
    exact ne_zero_eval₂_single (mt (taylor_eq_zero _ _).mp hf') (by positivity)
end Line

namespace Line
variable (L : Line k) (ι : k →+* K) (x : Option K) (e : ℕ+)

def subst : Sol ((C : K →+* K⸨X⸩).comp ι) L.R :=
  L.eval _ _ (eval₂_coord_ne x e ι L.ne).isUnit

@[simp] theorem subst_t : L.subst ι x e L.t = coord x e := L.eval_t ..

theorem subst_poly (f : k[X]) :
    L.subst ι x e (algebraMap k[X] L.R f) =
      f.eval₂ (C.comp ι) (coord x e) := by
  rw [L.sol_poly, subst_t]

theorem injective_subst : Function.Injective (L.subst ι x e) := by
  change Function.Injective (L.subst ι x e).toRingHom
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers L.d)]
  intro f g
  constructor
  · exact congrArg _
  · contrapose!
    intro h
    rw [← sub_ne_zero, ← map_sub, ← map_sub, Sol.coe_toRingHom, subst_poly]
    exact eval₂_coord_ne _ _ _ (sub_ne_zero.mpr fun he => h (congrArg _ he))

theorem expand_subst (d : ℕ+) (r : L.R) :
    expand d (L.subst ι x e r) = L.subst ι x (d*e) r := by
  have h : (expand d).toRingHom.comp (L.subst ι x e).toRingHom =
      (L.subst ι x (d*e)).toRingHom :=
    L.hom_ext (by simp) (by simp [expand_coord])
  exact DFunLike.congr_fun h r

theorem mapHom_subst (f : K →+* F) (r : L.R) :
    mapHom f (L.subst ι x e r) = L.subst (f.comp ι) (x.map f) e r := by
  have h : (mapHom f).comp (L.subst ι x e).toRingHom =
      (L.subst (f.comp ι) (x.map f) e).toRingHom :=
    L.hom_ext (by simp) (by simp [mapHom_coord])
  exact DFunLike.congr_fun h r

theorem rescale_subst (u : Kˣ) (hu : u ^ (e : ℕ) = 1) (r : L.R) :
    rescale u (L.subst ι x e r) = L.subst ι x e r := by
  have h : (rescale u).toRingHom.comp (L.subst ι x e).toRingHom =
      (L.subst ι x e).toRingHom :=
    L.hom_ext (by simp) (by simp [rescale_coord _ _ _ hu])
  exact DFunLike.congr_fun h r

variable {L} in
theorem Change.subst_hom {σ : k →+* F} {M : Line F} (h : Change σ L M)
    (f : F →+* K) (r : L.R) :
    M.subst f x e (h.hom r) = L.subst (f.comp σ) x e r := by
  have h : (M.subst f x e).toRingHom.comp h.hom =
      (L.subst (f.comp σ) x e).toRingHom :=
    L.hom_ext (by simp) (by simp)
  exact DFunLike.congr_fun h r

variable (f : k[X])

theorem coeff_subst_some (y : K) (n : ℕ) :
    (L.subst ι (some y) e (algebraMap k[X] L.R f)).coeff ((n : ℤ) * e) =
      (taylor y (f.map ι)).coeff n := by
  rw [subst_poly, eval₂_coord_some, coeff_eval₂_single _ (by positivity)]

theorem coeff_subst_some_ne (y : K) {i : ℤ} (hi : ∀ n : ℕ, i ≠ (n : ℤ) * e) :
    (L.subst ι (some y) e (algebraMap k[X] L.R f)).coeff i = 0 := by
  rw [subst_poly, eval₂_coord_some, coeff_eval₂_single_ne _ hi]

theorem coeff_subst_none (n : ℕ) :
    (L.subst ι none e (algebraMap k[X] L.R f)).coeff (-(n : ℤ) * e) = ι (f.coeff n) := by
  rw [subst_poly, coord_none, ← eval₂_map, neg_mul, ← mul_neg,
    coeff_eval₂_single _ (neg_ne_zero.mpr (by positivity)), coeff_map]

theorem coeff_subst_none_ne {i : ℤ} (hi : ∀ n : ℕ, i ≠ -(n : ℤ) * e) :
    (L.subst ι none e (algebraMap k[X] L.R f)).coeff i = 0 := by
  rw [subst_poly, coord_none, ← eval₂_map]
  exact coeff_eval₂_single_ne _ (by simpa only [mul_neg, neg_mul] using hi)

theorem subst_poly_eq_zero :
    L.subst ι x e (algebraMap k[X] L.R f) = 0 ↔ f = 0 := by
  simp [(L.injective_subst ι x e).eq_iff' (map_zero _), L.injective.eq_iff' (map_zero _)]

theorem coeff_subst_zero (y : K) :
    (L.subst ι (some y) e (algebraMap k[X] L.R f)).coeff 0 = f.eval₂ ι y := by
  simpa [taylor_coeff_zero, eval_map] using L.coeff_subst_some ι e f y 0

theorem order_of_coeff {s : K⸨X⸩} {j : ℤ} (h : s.coeff j ≠ 0)
    (h' : ∀ i < j, s.coeff i = 0) :
    s.order = j :=
  le_antisymm ((hasOrder_order s).le h) <|
    (hasOrder_iff_of_ne_zero (by rintro rfl; simp at h)).mp (hasOrder_iff.mpr h')

theorem order_subst_some (y : K) :
    (L.subst ι (some y) e (algebraMap k[X] L.R f)).order =
      (rootMultiplicity y (f.map ι) : ℤ) * e := by
  by_cases hf : f = 0
  · simp [hf]
  rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
  apply order_of_coeff
  · rw [coeff_subst_some]
    exact trailingCoeff_nonzero_iff_nonzero.mpr
      (mt (taylor_eq_zero _ _).mp (Polynomial.map_ne_zero hf))
  · intro i hi
    by_cases he : ∃ n : ℕ, i = (n : ℤ) * e
    · obtain ⟨n,rfl⟩ := he
      rw [coeff_subst_some]
      exact coeff_eq_zero_of_lt_natTrailingDegree <|
        Int.ofNat_lt.mp ((mul_lt_mul_iff_left₀ (by positivity)).mp hi)
    · exact L.coeff_subst_some_ne ι e f y (not_exists.mp he)

theorem order_subst_none :
    (L.subst ι none e (algebraMap k[X] L.R f)).order =
      -(f.natDegree : ℤ) * e := by
  by_cases hf : f = 0
  · simp [hf]
  apply order_of_coeff
  · rw [coeff_subst_none]
    exact (_root_.map_ne_zero ι).mpr (leadingCoeff_ne_zero.mpr hf)
  · intro i hi
    by_cases he : ∃ n : ℕ, i = -(n : ℤ) * e
    · obtain ⟨n,rfl⟩ := he
      rw [coeff_subst_none, coeff_eq_zero_of_natDegree_lt, map_zero]
      exact Int.ofNat_lt.mp <| neg_lt_neg_iff.mp ((mul_lt_mul_iff_left₀ (by positivity)).mp hi)
    · exact L.coeff_subst_none_ne ι e f (not_exists.mp he)
theorem hasOrder_subst_some (y : K) :
    HasOrder (L.subst ι (some y) e (algebraMap k[X] L.R f)) 0 :=
  (hasOrder_order _).mono (by rw [order_subst_some]; positivity)

theorem hasOrder_subst_none_iff (n : ℤ) :
    HasOrder (L.subst ι none e (algebraMap k[X] L.R f)) (-n * e) ↔
      algebraMap k[X] L.R f ∈ L.Bdd n := by
  by_cases hf : f = 0
  · simp [hf, hasOrder_zero]
  rw [hasOrder_iff_of_ne_zero (mt (L.subst_poly_eq_zero ι none e f).mp hf),
    order_subst_none, algebraMap_mem_Bdd, imp_iff_right hf,
    mul_le_mul_iff_left₀ (by positivity), neg_le_neg_iff]

theorem hasOrder_subst_none {r : L.R} {n : ℤ} (h : r ∈ L.Bdd n) :
    HasOrder (L.subst ι none e r) (-n * e) := by
  obtain ⟨_,_,rfl⟩ := L.mem_Bdd.mp h
  exact (L.hasOrder_subst_none_iff ..).mpr h

theorem polynomial_of_subst {r : L.R} (hd : (L.d.map ι).Splits)
    (h : ∀ y : K, L.d.eval₂ ι y = 0 → ∃ e : ℕ+, HasOrder (L.subst ι (some y) e r) 0) :
    ∃ f : k[X], algebraMap k[X] L.R f = r := by
  classical
  by_cases hr : r = 0
  · exact ⟨0, by simp [hr]⟩
  obtain ⟨n,f,hf⟩ := IsLocalization.Away.surj L.d r
  rw [← _root_.map_pow] at hf
  suffices L.d^n ∣ f by
    obtain ⟨g, rfl⟩ := this
    rw [_root_.map_mul, _root_.map_pow, mul_comm] at hf
    exact ⟨g, (mul_left_cancel₀ (pow_ne_zero _ L.d_unit.ne_zero) hf).symm⟩
  have hn := pow_ne_zero n L.ne
  have hn' := Polynomial.map_ne_zero (f := ι) hn
  rw [← Polynomial.map_dvd_map' ι]
  apply Splits.dvd_of_roots_le_roots (by rw [Polynomial.map_pow]; exact hd.pow _) hn'
  rw [Multiset.le_iff_count]
  intro y
  rw [count_roots,count_roots]
  by_cases hy : L.d.eval₂ ι y = 0
  · obtain ⟨e,he⟩ := h y hy
    rw [← Int.ofNat_le, ← mul_le_mul_iff_left₀ (show 0 < (e : ℤ) by positivity),
      ← L.order_subst_some, ← L.order_subst_some, ← hf, _root_.map_mul]
    have hr' : L.subst ι (some y) e r ≠ 0 := by
      rw [← map_zero (L.subst ..)]
      exact (L.injective_subst ..).ne hr
    rw [order_mul hr' (mt (L.subst_poly_eq_zero ..).mp hn)]
    exact le_add_of_nonneg_left ((hasOrder_iff_of_ne_zero hr').mp he)
  · refine le_trans (not_lt.mp (mt (rootMultiplicity_pos hn').mp ?_)) (Nat.zero_le _)
    rw [IsRoot, eval_map, eval₂_pow]
    exact pow_ne_zero _ hy

end Line

namespace Cover

variable {L : Line k} (A : Cover L)
  (ι : k →+* K) (x : Option K) (e : ℕ+)

/-- Coefficient, indexed from the top, of a regular element's characteristic polynomial.
Arbitrary polynomial projection for nonregular elements. Use with `i ≤ A.deg`. -/
def chi (a : A) (i : ℕ) : k[X] :=
  L.poly ((A.charpoly a).coeff (A.deg - i))

/-- Evaluate as `p.val a`. -/
abbrev Branch :=
  A.Fiber (C.comp ι) (Line.coord x e)

/-- All branches defined over K, with ramification dividing e. -/
def Unwinds : Prop :=
  Fintype.card (A.Branch ι x e) = A.deg


def branchEquiv :
    A.Branch ι x e ≃ Sol (L.subst ι x e).toRingHom A :=
  A.fiberEquiv _ (Line.eval₂_coord_ne x e ι L.ne).isUnit

open scoped TensorProduct in
theorem exists_unwinds [CharZero K] [IsAlgClosed K] :
    ∃ e, A.Unwinds ι x e := by
  obtain ⟨e,h⟩ := MumfordTate.Puiseux.splits_tensor A (L.subst ι x 1).toRingHom
  have E : (expand e).toRingHom.comp (L.subst ι x 1).toRingHom =
      (L.subst ι x e).toRingHom :=
    DFunLike.ext _ _ fun r => (L.expand_subst _ _ _ _ _).trans (by simp)
  rw [E] at h
  refine ⟨e, ?_⟩
  let := (L.subst ι x e).toRingHom.toAlgebra
  have : Algebra.IsFiniteSplit K⸨X⸩ (K⸨X⸩ ⊗[L.R] A) := ⟨h⟩
  let := Fintype.ofEquiv _ (A.branchEquiv ι x e)
  rw [Unwinds, Fintype.card_congr (A.branchEquiv ι x e)]
  exact Sol.card_of_finiteSplit

variable {A ι x e}

theorem Unwinds.card (h : A.Unwinds ι x e) :
    Fintype.card (A.Branch ι x e) = A.deg := h

theorem Unwinds.isSplitting (h : A.Unwinds ι x e) :
    A.IsSplitting (fun p : A.Branch ι x e => p) :=
  isSplitting_of_card (Line.eval₂_coord_ne x e ι L.ne) h

theorem IsSplitting.unwinds {I : Type} [Fintype I] {b : I → A.Branch ι x e}
    (h : A.IsSplitting b) : A.Unwinds ι x e := by
  rw [Unwinds, ← Fintype.card_congr (Equiv.ofBijective b h.bijective)]
  exact h.card

theorem Unwinds.charpoly (h : A.Unwinds ι x e) (a : A) :
    (A.charpoly a).map (L.subst ι x e).toRingHom =
      ∏ p : A.Branch ι x e, (X - Polynomial.C (p.val a)) :=
  h.isSplitting.charpoly a

namespace Branch

variable (p : A.Branch ι x e)

theorem t : p.val A.t = Line.coord x e := p.property

theorem algebraMap_apply (r : L.R) :
    p.val (algebraMap L.R A r) = L.subst ι x e r :=
  A.fiber_algebraMap p _ r

theorem poly (f : k[X]) :
    p.val (algebraMap k[X] A f) = f.eval₂ (C.comp ι) (Line.coord x e) := by
  rw [IsScalarTower.algebraMap_apply k[X] L.R A, p.algebraMap_apply, Line.subst_poly]

theorem smul (r : L.R) (a : A) :
    p.val (r • a) = L.subst ι x e r * p.val a := by
  rw [Algebra.smul_def, map_mul, algebraMap_apply]

theorem ext {p q : A.Branch ι x e} (h : ∀ a, p.val a = q.val a) : p = q :=
  Subtype.ext (DFunLike.ext _ _ h)

/-- Coefficient extension. -/
def map (f : K →+* F) : A.Branch (f.comp ι) (x.map f) e :=
  ⟨⟨(mapHom f).comp p.val.toRingHom, by simp⟩,
    show mapHom f (p.val A.t) = _ by rw [p.t, Line.mapHom_coord]⟩

@[simp] theorem map_apply (f : K →+* F) (a : A) :
    (p.map f).val a = mapHom f (p.val a) := rfl

theorem map_injective (f : K →+* F) :
    Function.Injective (fun p : A.Branch ι x e => p.map f) := fun _ _ h =>
  ext fun a => (mapHom f).injective (DFunLike.congr_fun (congrArg Subtype.val h) a)

/-- Further ramify. -/
def expand (d : ℕ+) : A.Branch ι x (d*e) :=
  ⟨⟨(LaurentSeries.expand d).toRingHom.comp p.val.toRingHom, by simp⟩,
    show LaurentSeries.expand d (p.val A.t) = _ by rw [p.t, Line.expand_coord]⟩
@[simp] theorem expand_apply (d : ℕ+) (a : A) :
    (p.expand d).val a = LaurentSeries.expand d (p.val a) := rfl

theorem expand_injective (d : ℕ+) :
    Function.Injective (fun p : A.Branch ι x e => p.expand d) := fun _ _ h =>
  ext fun a => LaurentSeries.expand_injective d
    (DFunLike.congr_fun (congrArg Subtype.val h) a)

/-- Rescale by a root of unity. -/
def rescale (u : Kˣ) (hu : u ^ (e : ℕ) = 1) : A.Branch ι x e :=
  ⟨⟨(LaurentSeries.rescale u).toRingHom.comp p.val.toRingHom, by simp⟩,
    show LaurentSeries.rescale u (p.val A.t) = _ by rw [p.t, Line.rescale_coord _ _ u hu]⟩

@[simp] theorem rescale_apply (u : Kˣ) (hu) (a : A) :
    (p.rescale u hu).val a = LaurentSeries.rescale u (p.val a) := rfl

theorem rescale_bijective (u : Kˣ) (hu) :
    Function.Bijective (fun p : A.Branch ι x e => p.rescale u hu) :=
  (Finite.injective_iff_bijective).mp fun _ _ h =>
    ext fun a => LaurentSeries.rescale_injective u
      (DFunLike.congr_fun (congrArg Subtype.val h) a)

end Branch

theorem splitting_branches_of_injective {I : Type} [Fintype I]
    {b : I → A.Branch ι x e} (hb : Function.Injective b)
    (h : Fintype.card I = A.deg) : A.IsSplitting b :=
  .of_injective (Line.eval₂_coord_ne x e ι L.ne) hb h

namespace Unwinds
variable (h : A.Unwinds ι x e)
include h

theorem splitting_map (f : K →+* F) :
    A.IsSplitting (fun p : A.Branch ι x e => p.map f) :=
  splitting_branches_of_injective (Branch.map_injective f) h

theorem splitting_expand (d : ℕ+) :
    A.IsSplitting (fun p : A.Branch ι x e => p.expand d) :=
  splitting_branches_of_injective (Branch.expand_injective d) h

theorem map (f : K →+* F) :
    A.Unwinds (f.comp ι) (x.map f) e :=
  (h.splitting_map f).unwinds

theorem expand (d : ℕ+) : A.Unwinds ι x (d*e) :=
  (h.splitting_expand d).unwinds

theorem of_dvd {d : ℕ+} (hd : e ∣ d) : A.Unwinds ι x d := by
  obtain ⟨c,rfl⟩ := hd
  rw [mul_comm]
  exact h.expand c

theorem bijective_map (f : K →+* F) :
    Function.Bijective (fun p : A.Branch ι x e => p.map f) :=
  (h.splitting_map f).bijective

theorem bijective_expand (d : ℕ+) :
    Function.Bijective (fun p : A.Branch ι x e => p.expand d) :=
  (h.splitting_expand d).bijective

/-- Compatibility with any other branch, without a divisibility hypothesis. -/
theorem expand_eq {d : ℕ+} (q : A.Branch ι x d) :
    ∃ p : A.Branch ι x e, ∀ a, LaurentSeries.expand d (p.val a) =
      LaurentSeries.expand e (q.val a) := by
  let q' : A.Branch ι x (d*e) := ⟨(q.expand e).val, by
    rw [(q.expand e).property, mul_comm]⟩
  obtain ⟨p,hp⟩ := (h.bijective_expand d).surjective q'
  exact ⟨p,fun a => DFunLike.congr_fun (congrArg Subtype.val hp) a⟩

theorem ext {a b : A} (hab : ∀ p : A.Branch ι x e, p.val a = p.val b) : a = b :=
  h.isSplitting.sol.isChange.injective (L.injective_subst ι x e) (funext hab)

end Unwinds

theorem exists_unwinds_of_finite [CharZero K] [IsAlgClosed K]
    (A : Cover L) (ι : k →+* K) {S : Set (Option K)} (hS : S.Finite) :
    ∃ e, ∀ x ∈ S, A.Unwinds ι x e := by
  choose e he using A.exists_unwinds ι
  exact ⟨∏ x ∈ hS.toFinset, e x, fun x hx =>
    (he x).of_dvd (Finset.dvd_prod_of_mem _ (hS.mem_toFinset.mpr hx))⟩

namespace Change
variable {M : Line F} {B : Cover M}
  {σ : k →+* F} (u : Change σ A B)
  (τ : F →+* K)

def branch (x : Option K) (e : ℕ+) :
    B.Branch τ x e ≃ A.Branch (τ.comp σ) x e :=
  u.fiber (C.comp τ) (Line.coord x e)

@[simp] theorem branch_apply (p : B.Branch τ x e) (a : A) :
    (u.branch τ x e p).val a = p.val (u a) := rfl

@[simp] theorem branch_symm_apply (p : A.Branch (τ.comp σ) x e) (a : A) :
    ((u.branch τ x e).symm p).val (u a) = p.val a := by
  rw [← branch_apply, Equiv.apply_symm_apply]

include u in
theorem unwinds_iff :
    B.Unwinds τ x e ↔ A.Unwinds (τ.comp σ) x e := by
  rw [Unwinds, Unwinds, Fintype.card_congr (u.branch τ x e), u.deg]

end Change

theorem mem_W_iff {a : A} {n : ℤ} :
    a ∈ A.W n ↔ a ∈ A.reg ∧
      ∀ (K : Type) [Field K] (ι : k →+* K) (e : ℕ+) (p : A.Branch ι none e),
      HasOrder (p.val a) (-n * e) :=
  ⟨fun h => ⟨h.1, fun K _ ι e p => h.2 K ι e p.val p.property⟩,
   fun h => ⟨h.1, fun K _ ι e p hp => h.2 K ι e ⟨p,hp⟩⟩⟩

end Cover

namespace Initial
/-! Initial coefficients of a product of linear factors commute with
specialization after rescaling. -/

variable {I : Type*}

theorem prod_aux (s : Finset I) {r : I → K⸨X⸩} {n : ℤ}
    (hr : ∀ i ∈ s, HasOrder (r i) n) (j : ℕ) :
    let a := (∏ i ∈ s, (X - Polynomial.C (r i))).coeff j
    let d := ((s.card : ℤ)-j)*n
    HasOrder a d ∧ a.coeff d =
      (∏ i ∈ s, (X - Polynomial.C ((r i).coeff n))).coeff j := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    cases j <;> simp [Polynomial.coeff_one,hasOrder_zero,hasOrder_one]
  | @insert i s hi ih =>
    dsimp only
    have h := hr i (Finset.mem_insert_self ..)
    specialize ih (fun k hk => hr k (Finset.mem_insert_of_mem hk))
    rw [Finset.prod_insert hi, Finset.prod_insert hi, sub_mul, sub_mul (a := (X : K[X])),
      Polynomial.coeff_sub, Polynomial.coeff_sub (R := K), coeff_C_mul, coeff_C_mul,
      Finset.card_insert_of_notMem hi]
    rw [show (((s.card + 1 : ℕ) : ℤ) - j) * n = n + ((s.card : ℤ)-j)*n by push_cast; ring]
    rw [HahnSeries.coeff_sub, h.coeff_mul_add (ih j).1, (ih j).2, sub_left_inj]
    constructor
    · refine HasOrder.sub ?_ (h.mul (ih j).1)
      cases j with
      | zero => simp [hasOrder_zero]
      | succ j =>
        rw [coeff_X_mul]; push_cast
        rw [show n + ((s.card : ℤ)- (j+1))*n = ((s.card : ℤ)-j)*n by ring]
        exact (ih j).1
    · cases j with
      | zero => simp
      | succ j =>
        rw [coeff_X_mul, coeff_X_mul]; push_cast
        rw [show n + ((s.card : ℤ)- (j+1))*n = ((s.card : ℤ)-j)*n by ring]
        exact (ih j).2

theorem bound_root {P : K⸨X⸩[X]} (hP : P.Monic) {d : ℕ} (hd : P.natDegree = d)
    {n : ℤ} (hc : ∀ i ≤ d, HasOrder (P.coeff (d-i)) ((i : ℤ) * n))
    {r : K⸨X⸩} (hr : P.eval r = 0) :
    HasOrder r n := by
  by_cases hz : r = 0
  · exact hz.symm ▸ hasOrder_zero n
  rw [hasOrder_iff_of_ne_zero hz]
  by_contra! hl
  rw [eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul, hd] at hr
  have h : HasOrder (r ^ d) ((d : ℤ)*r.order+1) := by
    rw [eq_neg_of_add_eq_zero_right hr]
    refine HasOrder.neg (hasOrder_sum fun j hj => ?_)
    rw [Finset.mem_range] at hj
    have h := hc (d-j) (by omega)
    rw [Nat.sub_sub_self hj.le, Int.ofNat_sub hj.le] at h
    refine (h.mul ((hasOrder_order _).pow _)).mono ?_
    have := mul_lt_mul_of_pos_left hl (show 0 < (d : ℤ)-j by omega)
    rw [sub_mul] at this
    omega
  rw [hasOrder_iff_of_ne_zero (pow_ne_zero _ hz), order_pow, nsmul_eq_mul] at h
  omega

end Initial

namespace Cover

variable {L : Line k} {A : Cover L} {ι : k →+* K} {x : Option K} {e : ℕ+}
  {a : A} {n : ℤ}

theorem Unwinds.initial (h : A.Unwinds ι x e)
    (ha : ∀ p : A.Branch ι x e, HasOrder (p.val a) n)
    (i : ℕ) (hi : i ≤ A.deg) :
    let c := L.subst ι x e ((A.charpoly a).coeff (A.deg-i))
    HasOrder c ((i : ℤ) * n) ∧ c.coeff ((i : ℤ) * n) =
      (∏ p : A.Branch ι x e, (X - Polynomial.C ((p.val a).coeff n))).coeff (A.deg-i) := by
  have hf := Initial.prod_aux Finset.univ (fun p _ => ha p) (A.deg-i)
  rw [← h.charpoly, coeff_map, Finset.card_univ, h.card,
    Int.ofNat_sub hi, sub_sub_cancel] at hf
  exact hf

theorem Branch.hasOrder_of_charpoly (p : A.Branch ι x e)
    (hc : ∀ i ≤ A.deg,
      HasOrder (L.subst ι x e ((A.charpoly a).coeff (A.deg-i))) ((i : ℤ) * n)) :
    HasOrder (p.val a) n := by
  refine Initial.bound_root ((A.monic_charpoly a).map (L.subst ι x e).toRingHom)
    (d := A.deg) ?_ ?_ ?_
  · rw [(A.monic_charpoly a).natDegree_map, natDegree_charpoly]
  · simpa only [coeff_map, Sol.coe_toRingHom] using hc
  · rw [eval_map, ← show (A.res p.val) = L.subst ι x e from
      L.sol_ext (p.t.trans (L.subst_t ..).symm)]
    exact A.eval₂_charpoly p.val a
theorem Unwinds.hasOrder_iff (h : A.Unwinds ι x e) :
    (∀ p : A.Branch ι x e, HasOrder (p.val a) n) ↔
      ∀ i ≤ A.deg,
        HasOrder (L.subst ι x e ((A.charpoly a).coeff (A.deg-i))) ((i : ℤ) * n) :=
  ⟨fun ha i hi => (h.initial ha i hi).1,
   fun hc p => p.hasOrder_of_charpoly hc⟩

theorem Branch.hasOrder_none (p : A.Branch ι none e) (ha : a ∈ A.W n) :
    HasOrder (p.val a) (-n * e) :=
  ((mem_W_iff).mp ha).2 K ι e p

theorem Branch.hasOrder_some {x : K} (p : A.Branch ι (some x) e) (ha : a ∈ A.reg) :
    HasOrder (p.val a) 0 := by
  obtain ⟨f,hf,h⟩ := ha
  let g := (L.subst ι (some x) e).toRingHom.comp (algebraMap k[X] L.R)
  refine Initial.bound_root (hf.map g) rfl ?_ ?_
  · intro i hi
    rw [mul_zero, coeff_map]
    exact L.hasOrder_subst_some ..
  · have hg : g = p.val.toRingHom.comp (algebraMap k[X] A) :=
      DFunLike.ext _ _ fun r => by
        simp [g, p.poly, Line.subst_poly]
    rw [eval_map, hg, ← Sol.coe_toRingHom, ← hom_eval₂, h, map_zero]

theorem reg_of_charpoly
    (hc : ∀ i ≤ A.deg, (A.charpoly a).coeff (A.deg-i) ∈ (algebraMap k[X] L.R).range) :
    a ∈ A.reg := by
  have : A.charpoly a ∈ lifts (algebraMap k[X] L.R) := by
    rw [lifts_iff_coeff_lifts]
    intro j
    by_cases hj : j ≤ A.deg
    · rw [← Nat.sub_sub_self hj]
      exact hc _ (Nat.sub_le ..)
    · rw [coeff_eq_zero_of_natDegree_lt (by simpa using hj)]
      exact ⟨0,map_zero _⟩
  obtain ⟨f,hf⟩ := this
  change f.map _ = _ at hf
  refine ⟨f, L.injective.monic_map_iff.mpr ?_, ?_⟩
  · rw [hf]
    exact A.monic_charpoly a
  · rw [← aeval_def, ← aeval_map_algebraMap L.R, hf]
    exact A.aeval_charpoly a
theorem mem_W_of_charpoly
    (hc : ∀ i ≤ A.deg, (A.charpoly a).coeff (A.deg-i) ∈ L.Bdd (i*n)) :
    a ∈ A.W n := by
  refine mem_W_iff.mpr ⟨reg_of_charpoly (fun i hi => ⟨_,L.algebraMap_poly (hc i hi)⟩), ?_⟩
  intro K _ ι e p
  refine p.hasOrder_of_charpoly fun i hi => ?_
  rw [← mul_assoc, mul_neg]
  exact L.hasOrder_subst_none _ _ (hc i hi)

theorem charpoly_reg_of_branch
    (hd : (L.d.map ι).Splits)
    (h : ∀ y, L.d.eval₂ ι y = 0 → ∃ e, A.Unwinds ι (some y) e ∧
      ∀ p : A.Branch ι (some y) e, HasOrder (p.val a) 0) :
    ∀ i ≤ A.deg, (A.charpoly a).coeff (A.deg-i) ∈ (algebraMap k[X] L.R).range := by
  intro i hi
  refine L.polynomial_of_subst ι hd fun y hy => ?_
  obtain ⟨e,he,h⟩ := h y hy
  exact ⟨e, by simpa using he.hasOrder_iff.mp h i hi⟩

theorem reg_of_branch
    (hd : (L.d.map ι).Splits)
    (h : ∀ y, L.d.eval₂ ι y = 0 → ∃ e, A.Unwinds ι (some y) e ∧
      ∀ p : A.Branch ι (some y) e, HasOrder (p.val a) 0) :
    a ∈ A.reg :=
  reg_of_charpoly (charpoly_reg_of_branch hd h)

variable [CharZero k]

theorem reg_iff_charpoly :
    a ∈ A.reg ↔
      ∀ i ≤ A.deg, (A.charpoly a).coeff (A.deg-i) ∈ (algebraMap k[X] L.R).range := by
  refine ⟨fun ha => ?_, reg_of_charpoly⟩
  let ι := algebraMap k (AlgebraicClosure k)
  refine charpoly_reg_of_branch (ι := ι) (IsAlgClosed.splits _) fun y _ => ?_
  obtain ⟨e,he⟩ := A.exists_unwinds ι (some y)
  exact ⟨e,he,fun p => p.hasOrder_some ha⟩

theorem algebraMap_chi (ha : a ∈ A.reg) (i : ℕ) :
    algebraMap k[X] L.R (A.chi a i) = (A.charpoly a).coeff (A.deg-i) := by
  obtain ⟨f,hf⟩ := reg_iff_charpoly.mp ha (min i A.deg) (min_le_right ..)
  rw [show A.deg - min i A.deg = A.deg - i by omega] at hf
  rw [chi, ← hf, Line.poly_algebraMap]

theorem Unwinds.bdd (h : A.Unwinds ι none e) (ha : a ∈ A.reg)
    (hp : ∀ p : A.Branch ι none e, HasOrder (p.val a) (-n * e)) :
    ∀ i ≤ A.deg, (A.charpoly a).coeff (A.deg-i) ∈ L.Bdd (i*n) := by
  intro i hi
  rw [← algebraMap_chi ha, ← L.hasOrder_subst_none_iff ι e, algebraMap_chi ha]
  rw [← mul_neg, mul_assoc]
  exact h.hasOrder_iff.mp hp i hi

theorem mem_W_iff_charpoly :
    a ∈ A.W n ↔
      ∀ i ≤ A.deg, (A.charpoly a).coeff (A.deg-i) ∈ L.Bdd (i*n) := by
  obtain ⟨e,h⟩ := A.exists_unwinds (algebraMap k (AlgebraicClosure k)) none
  exact ⟨fun ha => h.bdd ha.1 (fun p => p.hasOrder_none ha), mem_W_of_charpoly⟩

theorem Unwinds.mem_W_iff (h : A.Unwinds ι none e) :
    a ∈ A.W n ↔ a ∈ A.reg ∧
      ∀ p : A.Branch ι none e, HasOrder (p.val a) (-n * e) :=
  ⟨fun ha => ⟨ha.1, fun p => p.hasOrder_none ha⟩,
   fun ha => mem_W_of_charpoly <| h.bdd ha.1 ha.2⟩

theorem natDegree_chi (ha : a ∈ A.W n) (i : ℕ) (hi : i ≤ A.deg)
    (h : A.chi a i ≠ 0) :
    ((A.chi a i).natDegree : ℤ) ≤ i*n :=
  L.poly_degree (mem_W_iff_charpoly.mp ha i hi) h

omit [CharZero k] in
@[simp] theorem chi_zero_index (a : A) : A.chi a 0 = 1 := by
  rw [chi, Nat.sub_zero, ← natDegree_charpoly A a, (A.monic_charpoly a).coeff_natDegree]
  simpa using L.poly_algebraMap 1

theorem Unwinds.zero (h : A.Unwinds ι none e) (ha : a ∈ A.reg)
    (hp : ∀ p : A.Branch ι none e, HasOrder (p.val a) 1) :
    a = 0 := by
  refine h.ext fun p => ?_
  rw [map_zero]
  refine eq_zero_of_forall_hasOrder fun n => p.hasOrder_of_charpoly fun i hi => ?_
  have h' := h.hasOrder_iff.mp hp i hi
  rcases i.eq_zero_or_pos with rfl | hi'
  · simpa using h'
  rw [← algebraMap_chi ha] at h' ⊢
  by_cases h₀ : A.chi a i = 0
  · simp [h₀, hasOrder_zero]
  rw [hasOrder_iff_of_ne_zero (mt (L.subst_poly_eq_zero ..).mp h₀),
    Line.order_subst_none, neg_mul] at h'
  have := show 0 ≤ ((A.chi a i).natDegree : ℤ)*e by positivity
  omega

theorem W_neg (A : Cover L) (hn : n < 0) :
    A.W n = ⊥ := by
  obtain ⟨e,h⟩ := A.exists_unwinds (algebraMap k (AlgebraicClosure k)) none
  exact le_bot_iff.mp fun a ha =>
    h.zero ha.1 fun p => (p.hasOrder_none ha).mono
      (Int.add_one_le_iff.mpr (mul_pos (by omega) (by positivity)))

theorem reg_iff_exists_W :
    a ∈ A.reg ↔ ∃ n : ℕ, a ∈ A.W n := by
  refine ⟨fun ha => ?_, by rintro ⟨n,hn⟩; exact hn.1⟩
  let ι := algebraMap k (AlgebraicClosure k)
  obtain ⟨e,h⟩ := A.exists_unwinds ι none
  obtain ⟨n,hn⟩ := exists_forall_hasOrder (fun p : A.Branch ι none e => p.val a)
  exact ⟨(-n).toNat, h.mem_W_iff.mpr ⟨ha, fun p => (hn p).mono (by
    rw [neg_mul, neg_le]
    exact le_trans (Int.self_le_toNat _)
      (le_mul_of_one_le_right (by positivity) (by have := e.pos; omega)))⟩⟩

omit [CharZero k] in
theorem exists_d_pow_smul_reg (a : A) :
    ∃ n : ℕ, L.d^n • a ∈ A.reg := by
  have h := Algebra.IsIntegral.isIntegral (R := L.R) a
  obtain ⟨⟨_,n,rfl⟩,ha⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers L.d) a h
  exact ⟨n,ha⟩
namespace Change
variable {M : Line K} {B : Cover M}
  (u : Change ι A B)

theorem reg_iff :
    u a ∈ B.reg ↔ a ∈ A.reg := by
  have : CharZero K := charZero_of_injective_ringHom ι.injective
  let τ := algebraMap K (AlgebraicClosure K)
  constructor
  · intro ha
    refine reg_of_branch (ι := τ.comp ι) (IsAlgClosed.splits _) fun y _ => ?_
    obtain ⟨e,h⟩ := A.exists_unwinds (τ.comp ι) (some y)
    refine ⟨e,h,fun p => ?_⟩
    rw [← u.branch_symm_apply]
    exact Branch.hasOrder_some _ ha
  · intro ha
    refine reg_of_branch (ι := τ) (IsAlgClosed.splits _) fun y _ => ?_
    obtain ⟨e,h⟩ := B.exists_unwinds τ (some y)
    exact ⟨e,h,fun p => (u.branch τ _ _ p).hasOrder_some ha⟩
theorem W_iff :
    u a ∈ B.W n ↔ a ∈ A.W n := by
  have : CharZero K := charZero_of_injective_ringHom ι.injective
  let τ := algebraMap K (AlgebraicClosure K)
  obtain ⟨e,h⟩ := B.exists_unwinds τ none
  rw [h.mem_W_iff, ((u.unwinds_iff τ).mp h).mem_W_iff, u.reg_iff,
    ← (u.branch τ none e).forall_congr_right]
  rfl

theorem chi (ha : a ∈ A.reg) (i : ℕ) :
    B.chi (u a) i = (A.chi a i).map ι := by
  have : CharZero K := charZero_of_injective_ringHom ι.injective
  apply M.injective
  rw [algebraMap_chi (u.reg_iff.mpr ha), ← u.line.hom_poly,
    algebraMap_chi ha, u.charpoly, coeff_map, u.deg]

end Change
end Cover

end OAI.NumberTheory.Transcendence.Curves
