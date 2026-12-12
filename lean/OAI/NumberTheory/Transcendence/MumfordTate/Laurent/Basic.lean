module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Laurent series basics

* `HasOrder x n`: order **at least** `n` (`n : ℤ`).
* `mapHom`: coefficient ring hom.
* `expand`: substitute `X ↦ X^e`.
* `rescale`: substitute `X ↦ u * X`.

All based directly on Mathlib `LaurentSeries` (abbreviation `HahnSeries ℤ`).
`R⸨X⸩` notation. `HahnSeries.single i a` for monomials (annotate exponent or
result type if ambiguous); `HahnSeries.C` for constants; `HahnSeries.ofPowerSeries ℤ R`
also written coercion.

## Import convention

Please import this module and **open scoped LaurentSeries** everywhere Laurent series
are used. This scope corrects a Mathlib diamond otherwise affecting `Algebra R R⸨X⸩`
(to agree definitionally with scalar action; algebraMap = HahnSeries.C).
As in Mathlib generally, beware instantiating non-canonical algebra structures
(e.g. `Algebra R[X] R` would conflict with the canonical `Algebra R[X] R⸨X⸩`).
Use `algebraMap`, not coercion, from polynomials to Laurent series
(coercion may go through `RatFunc` for field coefficients; not definitionally equal).
-/

@[expose] public section
noncomputable section

namespace LaurentSeries
attribute [scoped instance low] HahnSeries.powerSeriesAlgebra
end LaurentSeries

namespace LaurentSeries

open scoped PowerSeries
open HahnSeries

variable {R S T K : Type*} [CommRing R] [CommRing S] [CommRing T] [Field K]

section Algebra
open scoped Polynomial RatFunc

scoped instance [Algebra S R] : IsScalarTower S R⟦X⟧ R⸨X⸩ :=
  .of_algebraMap_eq fun s => ((ofPowerSeriesAlg ℤ S).commutes s).symm

scoped instance : IsScalarTower R[X] R⟦X⟧ R⸨X⸩ :=
  .of_algebraMap_eq fun _ => rfl

scoped instance [Algebra S R] : IsScalarTower S R[X] R⸨X⸩ :=
  .of_algebraMap_eq fun s =>
    show C (algebraMap S R s) =
      (ofPowerSeries ℤ R) (Polynomial.C (algebraMap S R s) : R[X]) from by
        rw [Polynomial.coe_C, ofPowerSeries_C]

scoped instance [Algebra S K] : IsScalarTower S K⟮X⟯ K⸨X⸩ :=
  .to₁₃₄ S K[X] K⟮X⟯ K⸨X⸩

scoped instance : FaithfulSMul R R⸨X⸩ :=
  (faithfulSMul_iff_algebraMap_injective ..).mpr C_injective

scoped instance [CharZero R] : CharZero R⸨X⸩ :=
  charZero_of_injective_ringHom (C_injective (R := R))

scoped instance (p : ℕ) [CharP R p] : CharP R⸨X⸩ p :=
  charP_of_injective_ringHom (C_injective (R := R)) _

end Algebra

/-! ## Lower bounds on the order -/

/-- `x.HasOrder n` (when `x` has type `R⸨X⸩`): `x` has order **at least** `n`. -/
def HasOrder (x : R⸨X⸩) (n : ℤ) : Prop := (n : WithTop ℤ) ≤ x.orderTop

variable {x y : R⸨X⸩} {m n : ℤ}

lemma hasOrder_iff : HasOrder x n ↔ ∀ i, i < n → x.coeff i = 0 := by
  simp only [HasOrder, le_orderTop_iff_forall, WithTop.coe_lt_coe]

lemma HasOrder.coeff_eq_zero (hx : HasOrder x n) {i : ℤ} (h : i < n) :
    x.coeff i = 0 := hasOrder_iff.mp hx i h

lemma HasOrder.le (hx : HasOrder x n) {i : ℤ} (hi : x.coeff i ≠ 0) :
    n ≤ i := le_of_not_gt fun h => hi (hx.coeff_eq_zero h)

lemma HasOrder.mono (hx : HasOrder x n) (h : m ≤ n) :
    HasOrder x m := (WithTop.coe_le_coe.mpr h).trans hx

lemma hasOrder_iff_of_ne_zero (hx : x ≠ 0) :
    HasOrder x n ↔ n ≤ x.order := by
  rw [HasOrder, ← order_eq_orderTop_of_ne_zero hx, WithTop.coe_le_coe]

lemma hasOrder_order (x : R⸨X⸩) : HasOrder x x.order :=
  hasOrder_iff.mpr fun _ => coeff_eq_zero_of_lt_order

lemma exists_forall_hasOrder {ι : Type*} [Finite ι] (f : ι → R⸨X⸩) :
    ∃ n, ∀ i, HasOrder (f i) n := by
  obtain ⟨n, h⟩ := (Set.finite_range fun i => (f i).order).bddBelow
  exact ⟨n, fun i => (hasOrder_order _).mono (h (Set.mem_range_self i))⟩

lemma eq_zero_of_forall_hasOrder (h : ∀ n, HasOrder x n) : x = 0 := by
  ext i; exact (h (i+1)).coeff_eq_zero (by omega)

@[simp]
lemma hasOrder_zero (n : ℤ) : HasOrder (0 : R⸨X⸩) n := by
  simp [HasOrder]

lemma hasOrder_single (n : ℤ) (r : R) : HasOrder (single n r) n :=
  orderTop_single_le

lemma hasOrder_C (r : R) : HasOrder (C r) 0 :=
  hasOrder_single 0 r

lemma hasOrder_one : HasOrder (1 : R⸨X⸩) 0 :=
  hasOrder_C 1

lemma HasOrder.add (hx : HasOrder x n) (hy : HasOrder y n) :
    HasOrder (x+y) n :=
  le_trans (le_min hx hy) min_orderTop_le_orderTop_add

lemma HasOrder.neg (hx : HasOrder x n) : HasOrder (-x) n := by
  rwa [HasOrder, orderTop_neg]

lemma HasOrder.sub (hx : HasOrder x n) (hy : HasOrder y n) :
    HasOrder (x-y) n := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma HasOrder.mul (hx : HasOrder x m) (hy : HasOrder y n) :
    HasOrder (x*y) (m+n) := by
  rw [HasOrder, WithTop.coe_add]
  exact (add_le_add hx hy).trans orderTop_add_le_mul

lemma HasOrder.pow (hx : HasOrder x n) (k : ℕ) :
    HasOrder (x ^ k) (k * n) := by
  induction k with
  | zero => simpa using (hasOrder_one (R := R))
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

lemma HasOrder.smul {α : Type*} [SMulZeroClass α R]
    (hx : HasOrder x n) (r : α) : HasOrder (r • x) n :=
  le_trans hx (orderTop_le_orderTop_smul ..)

lemma hasOrder_sum {ι : Type*} {s : Finset ι} {f : ι → R⸨X⸩}
    (h : ∀ i ∈ s, HasOrder (f i) n) : HasOrder (∑ i ∈ s, f i) n :=
  Finset.sum_induction f (HasOrder · n) (fun _ _ hx hy => hx.add hy) (hasOrder_zero _) h

lemma hasOrder_prod {ι : Type*} {s : Finset ι} {f : ι → R⸨X⸩} {g : ι → ℤ}
    (h : ∀ i ∈ s, HasOrder (f i) (g i)) :
    HasOrder (∏ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (hasOrder_one (R := R))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

lemma HasOrder.coeff_mul (hx : HasOrder x m) (hy : HasOrder y n) (i : ℤ) :
    (x*y).coeff i = ∑ j ∈ Finset.Icc m (i-n), x.coeff j * y.coeff (i-j) := by
  let e : ℤ ↪ (ℤ × ℤ) := ⟨fun j => (j,i-j), fun _ _ h => congrArg Prod.fst h⟩
  rw [HahnSeries.coeff_mul, Finset.sum_subset (s₂ := (Finset.Icc m (i-n)).map e), Finset.sum_map]
  · rfl
  · rintro ⟨j,k⟩ h
    obtain ⟨hj,hk,he⟩ := Finset.mem_antidiagonal.mp h
    have hk' := hy.le hk
    exact Finset.mem_map.mpr ⟨j, Finset.mem_Icc.mpr ⟨hx.le hj, by omega⟩,
      Prod.ext rfl (show i-j = k by omega)⟩
  · intro p hp h
    obtain ⟨j,-,rfl⟩ := Finset.mem_map.mp hp
    by_contra hn
    exact h (Finset.mem_antidiagonal.mpr
      ⟨left_ne_zero_of_mul hn, right_ne_zero_of_mul hn, add_sub_cancel ..⟩)

lemma HasOrder.coeff_mul_add (hx : HasOrder x m) (hy : HasOrder y n) :
    (x*y).coeff (m+n) = x.coeff m * y.coeff n := by
  simp [hx.coeff_mul hy]

@[simp]
lemma hasOrder_coe (f : R⟦X⟧) : HasOrder (f : R⸨X⸩) 0 :=
  hasOrder_iff.mpr fun i hi => by rw [PowerSeries.coeff_coe, ite_eq_left hi]

/-- Keep terms with nonnegative exponent, as a power series.
Unlike `powerSeriesPart`, no shifting of coefficients. -/
def regularPart (x : R⸨X⸩) : R⟦X⟧ :=
  PowerSeries.mk fun n => x.coeff n

@[simp]
lemma coeff_regularPart (x : R⸨X⸩) (n : ℕ) :
    PowerSeries.coeff n (regularPart x) = x.coeff n :=
  PowerSeries.coeff_mk ..

@[simp]
lemma constantCoeff_regularPart (x : R⸨X⸩) :
    PowerSeries.constantCoeff (regularPart x) = x.coeff 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_regularPart, Nat.cast_zero]

@[simp]
lemma regularPart_coe (f : R⟦X⟧) : regularPart (f : R⸨X⸩) = f := by
  ext i; rw [coeff_regularPart, coeff_coe_powerSeries]

lemma HasOrder.coe_regularPart (hx : HasOrder x 0) :
    (regularPart x : R⸨X⸩) = x := by
  ext i; rw [PowerSeries.coeff_coe]; split
  · exact (hx.coeff_eq_zero ‹_›).symm
  · rw [coeff_regularPart, Int.natAbs_of_nonneg (by omega)]

lemma hasOrder_zero_iff :
    HasOrder x 0 ↔ ∃ f : R⟦X⟧, (f : R⸨X⸩) = x :=
  ⟨fun h => ⟨_, h.coe_regularPart⟩, by rintro ⟨f,rfl⟩; exact hasOrder_coe _⟩

lemma HasOrder.exists_coe_eq (hx : HasOrder x 0) :
    ∃ f : R⟦X⟧, (f : R⸨X⸩) = x :=
  hasOrder_zero_iff.mp hx

lemma hasOrder_single_one_mul_iff :
    HasOrder (single m 1 * x) n ↔ HasOrder x (n-m) := by
  constructor
  · intro h
    have := (hasOrder_single (-m) 1).mul h
    rw [← mul_assoc, single_mul_single, neg_add_cancel, one_mul,
        show single (0:ℤ) (1:R) = 1 from rfl, one_mul] at this
    exact this.mono (by omega)
  · intro h
    exact ((hasOrder_single _ _).mul h).mono (by omega)

lemma HasOrder.exists_single_mul_eq (hx : HasOrder x m) :
    ∃ f : R⟦X⟧, single m 1 * (f : R⸨X⸩) = x := by
  obtain ⟨f,h⟩ := (((hasOrder_single (-m) 1).mul hx).mono (m := 0) (by omega)).exists_coe_eq
  exact ⟨f, by rw [h, ← mul_assoc]; simp⟩

lemma isUnit_single_one (m : ℤ) : IsUnit (single m (1:R)) :=
  IsUnit.of_mul_eq_one (single (-m) 1) (by simp)

lemma HasOrder.isUnit (hx : HasOrder x m) (hu : IsUnit (x.coeff m)) :
    IsUnit x := by
  obtain ⟨f,rfl⟩ := hx.exists_single_mul_eq
  rw [coeff_single_mul, one_mul, sub_self, ← Nat.cast_zero, coeff_coe_powerSeries,
      PowerSeries.coeff_zero_eq_constantCoeff] at hu
  exact (isUnit_single_one m).mul ((PowerSeries.isUnit_iff_constantCoeff.mpr hu).map _)

/-- Build a Laurent series with given lower bound on its order. -/
def mkOfBound (a : ℤ → R) (n : ℤ) (h : ∀ i < n, a i = 0) : R⸨X⸩ :=
  ofSuppBddBelow a ⟨n, fun _ hi => le_of_not_gt fun h' => hi (h _ h')⟩

@[simp]
lemma coeff_mkOfBound (a : ℤ → R) (n : ℤ) (h) (i : ℤ) :
    (mkOfBound a n h).coeff i = a i := rfl

lemma hasOrder_mkOfBound (a : ℤ → R) (n : ℤ) (h) :
    HasOrder (mkOfBound a n h) n := hasOrder_iff.mpr h

/-! ## Coefficient maps -/

variable (f : R →+* S)

private lemma hasOrder_map (hx : HasOrder x m) : HasOrder (x.map f) m :=
  hasOrder_iff.mpr fun i hi =>
    show f (x.coeff i) = 0 by rw [hx.coeff_eq_zero hi, map_zero]

/-- Coefficient ring hom. -/
def mapHom (f : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun x := x.map f
  map_zero' := by ext; exact map_zero f
  map_add' x y := by ext; exact map_add f _ _
  map_one' := by
    ext i
    change f ((1 : R⸨X⸩).coeff i) = _
    simp [coeff_one, apply_ite f]
  map_mul' x y := by
    have hx := hasOrder_order x
    have hy := hasOrder_order y
    ext i
    change f ((x*y).coeff i) = _
    rw [hx.coeff_mul hy, map_sum, (hasOrder_map f hx).coeff_mul (hasOrder_map f hy)]
    exact Finset.sum_congr rfl fun _ _ => map_mul f _ _

@[simp]
lemma coeff_mapHom (x : R⸨X⸩) (i : ℤ) :
    (mapHom f x).coeff i = f (x.coeff i) := rfl

@[simp]
lemma mapHom_single (i : ℤ) (r : R) :
    mapHom f (single i r) = single i (f r) := by
  ext; rw [coeff_mapHom, coeff_single, coeff_single]; split <;> simp

lemma mapHom_C (r : R) : mapHom f (C r) = C (f r) :=
  mapHom_single ..

lemma mapHom_algebraMap (r : R) :
    mapHom f (algebraMap R R⸨X⸩ r) = algebraMap S S⸨X⸩ (f r) :=
  mapHom_C ..

lemma mapHom_coe (g : R⟦X⟧) :
    mapHom f (g : R⸨X⸩) = PowerSeries.map f g := by
  ext; rw [coeff_mapHom, PowerSeries.coeff_coe, PowerSeries.coeff_coe]; split
  · exact map_zero _
  · exact (PowerSeries.coeff_map ..).symm

lemma mapHom_comp (g : S →+* T) (x : R⸨X⸩) :
    mapHom (g.comp f) x = mapHom g (mapHom f x) := rfl

@[simp]
lemma mapHom_id (x : R⸨X⸩) : mapHom (RingHom.id R) x = x := rfl

lemma HasOrder.mapHom (hx : HasOrder x n) : HasOrder (mapHom f x) n :=
  hasOrder_map f hx

variable {f}

lemma mapHom_injective (hf : Function.Injective f) :
    Function.Injective (mapHom f) := by
  intro x y h; ext
  apply hf
  rw [← coeff_mapHom, ← coeff_mapHom, h]

lemma hasOrder_mapHom_iff (hf : Function.Injective f) :
    HasOrder (mapHom f x) n ↔ HasOrder x n := by
  simp [hasOrder_iff, map_eq_zero_iff f hf]

lemma HasOrder.exists_mapHom {y : S⸨X⸩} (hy : HasOrder y n)
    (h : ∀ i, y.coeff i ∈ Set.range f) :
    ∃ x, HasOrder x n ∧ LaurentSeries.mapHom f x = y := by
  choose a ha using h
  refine ⟨mkOfBound (fun i => if i < n then 0 else a i) n (fun _ h => ite_eq_left h),
    hasOrder_mkOfBound .., ?_⟩
  ext i
  rw [coeff_mapHom, coeff_mkOfBound]; split
  · rw [map_zero, hy.coeff_eq_zero ‹_›]
  · exact ha i

lemma mem_range_mapHom {y : S⸨X⸩} :
    y ∈ Set.range (mapHom f) ↔ ∀ i, y.coeff i ∈ Set.range f := by
  constructor
  · rintro ⟨x,rfl⟩ i; exact ⟨x.coeff i, rfl⟩
  · intro h
    obtain ⟨x, -, hx⟩ := (hasOrder_order y).exists_mapHom h
    exact ⟨x,hx⟩

lemma mapHom_surjective (hf : Function.Surjective f) :
    Function.Surjective (mapHom f) :=
  fun _ => mem_range_mapHom.mpr fun _ => hf _

/-- Algebra hom version of `mapHom`. -/
def mapAlgHom [Algebra T R] [Algebra T S] (φ : R →ₐ[T] S) :
    R⸨X⸩ →ₐ[T] S⸨X⸩ where
  __ := mapHom φ.toRingHom
  commutes' r := (mapHom_C _ (algebraMap T R r)).trans (congrArg C (φ.commutes r))

@[simp]
lemma mapAlgHom_apply [Algebra T R] [Algebra T S] (φ : R →ₐ[T] S) (x : R⸨X⸩) :
    mapAlgHom φ x = mapHom φ.toRingHom x := rfl

/-! ## Expansion `X ↦ X^e` -/

/-- Substitute `X ↦ X^e`. -/
def expand (e : ℕ+) : R⸨X⸩ →ₐ[R] R⸨X⸩ :=
  embDomainAlgHom (.mulLeft (e : ℤ))
    (mul_right_injective₀ (by positivity : (e : ℤ) ≠ 0))
    (fun _ _ => mul_le_mul_iff_right₀ (by positivity : 0 < (e : ℤ)))

variable (e d : ℕ+)

@[simp]
lemma coeff_expand_mul (x : R⸨X⸩) (i : ℤ) :
    (expand e x).coeff ((e : ℤ) * i) = x.coeff i := by
  unfold expand; exact embDomain_coeff

lemma coeff_expand_of_not_dvd (x : R⸨X⸩) {i : ℤ} (hi : ¬ (e : ℤ) ∣ i) :
    (expand e x).coeff i = 0 := by
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨j,h⟩
  exact hi ⟨j,h.symm⟩

lemma coeff_expand (x : R⸨X⸩) (i : ℤ) :
    (expand e x).coeff i = if (e : ℤ) ∣ i then x.coeff (i / (e : ℤ)) else 0 := by
  split
  · rename_i h; obtain ⟨j,rfl⟩ := h
    rw [coeff_expand_mul, Int.mul_ediv_cancel_left _ (by positivity)]
  · exact coeff_expand_of_not_dvd e x ‹_›

@[simp]
lemma expand_single (i : ℤ) (r : R) :
    expand e (single i r) = single ((e : ℤ)*i) r :=
  embDomain_single

lemma expand_C (r : R) : expand e (C r) = C r :=
  (expand e).commutes r

lemma expand_injective : Function.Injective (expand (R := R) e) :=
  embDomain_injective

lemma orderTop_expand (x : R⸨X⸩) :
    (expand e x).orderTop = WithTop.map ((e : ℤ) * ·) x.orderTop :=
  orderTop_embDomain

lemma order_expand (x : R⸨X⸩) :
    (expand e x).order = (e : ℤ) * x.order := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' := (map_ne_zero_iff _ (expand_injective e)).mpr hx
  apply WithTop.coe_injective
  rw [order_eq_orderTop_of_ne_zero hx', orderTop_expand, ← order_eq_orderTop_of_ne_zero hx,
      WithTop.map_coe]

lemma hasOrder_expand_iff :
    HasOrder (expand e x) ((e : ℤ)*n) ↔ HasOrder x n := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' := (map_ne_zero_iff _ (expand_injective e)).mpr hx
  rw [hasOrder_iff_of_ne_zero hx', hasOrder_iff_of_ne_zero hx, order_expand,
    mul_le_mul_iff_right₀ (by positivity : 0 < (e : ℤ))]

lemma HasOrder.expand (hx : HasOrder x n) :
    HasOrder (expand e x) ((e : ℤ)*n) :=
  (hasOrder_expand_iff _).mpr hx

@[simp]
lemma expand_one (x : R⸨X⸩) : expand 1 x = x := by
  ext; simp [coeff_expand]

lemma expand_mul (x : R⸨X⸩) : expand (e*d) x = expand e (expand d x) := by
  have h : ((e*d:ℕ+) : ℤ) = (e:ℤ)*(d:ℤ) := by simp
  ext i
  by_cases hi : ((e*d:ℕ+) : ℤ) ∣ i
  · obtain ⟨j,rfl⟩ := hi
    rw [coeff_expand_mul, h, mul_assoc, coeff_expand_mul, coeff_expand_mul]
  rw [coeff_expand_of_not_dvd _ _ hi]
  by_cases hi' : (e:ℤ) ∣ i
  · obtain ⟨j,rfl⟩ := hi'
    rw [coeff_expand_mul, coeff_expand_of_not_dvd]
    rw [h] at hi
    exact fun hj => hi (mul_dvd_mul_left _ hj)
  · rw [coeff_expand_of_not_dvd _ _ hi']

lemma mapHom_expand (f : R →+* S) (x : R⸨X⸩) :
    mapHom f (expand e x) = expand e (mapHom f x) := by
  ext; rw [coeff_mapHom, coeff_expand, coeff_expand]
  split <;> simp

lemma expand_coe (g : R⟦X⟧) :
    expand e (g : R⸨X⸩) = PowerSeries.expand e e.pos.ne' g := by
  ext i
  by_cases hi : i < 0
  · rw [PowerSeries.coeff_coe, ite_eq_left hi]
    exact ((hasOrder_coe g).expand e).coeff_eq_zero (by simpa)
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
  rw [coeff_expand, ← Int.natCast_ediv, coeff_coe_powerSeries, coeff_coe_powerSeries,
      PowerSeries.coeff_expand]
  simp only [Int.natCast_dvd_natCast]

/-- Select coefficients at multiples of `e`, then divide their exponents by `e`. -/
def contract (e : ℕ+) (x : R⸨X⸩) : R⸨X⸩ :=
  mkOfBound (fun i => x.coeff ((e : ℤ)*i)) (min 0 x.order) (by
    intro i hi
    obtain ⟨hi0,hix⟩ := lt_min_iff.mp hi
    apply coeff_eq_zero_of_lt_order
    have he : 1 ≤ (e : ℤ) := by have := e.pos; omega
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonpos_right he hi0.le) hix)

@[simp]
lemma coeff_contract (x : R⸨X⸩) (i : ℤ) :
    (contract e x).coeff i = x.coeff ((e : ℤ)*i) := rfl

@[simp]
lemma contract_expand (x : R⸨X⸩) : contract e (expand e x) = x := by
  ext; rw [coeff_contract, coeff_expand_mul]

lemma mem_range_expand :
    x ∈ Set.range (expand e) ↔ ∀ i, ¬ (e : ℤ) ∣ i → x.coeff i = 0 := by
  constructor
  · rintro ⟨x,rfl⟩ i; exact coeff_expand_of_not_dvd e x
  · intro h
    refine ⟨contract e x, ?_⟩
    ext i; rw [coeff_expand]
    split
    · rw [coeff_contract, Int.mul_ediv_cancel' ‹_›]
    · exact (h i ‹_›).symm

/-! ## Rescaling `X ↦ u * X` -/

namespace RescaleAux

def aux (u : Rˣ) (x : R⸨X⸩) : R⸨X⸩ :=
  mkOfBound (fun i => ↑(u ^ i) * x.coeff i) x.order
    (fun _ h => by rw [coeff_eq_zero_of_lt_order h, mul_zero])

lemma coeff_aux (u : Rˣ) (x : R⸨X⸩) (i : ℤ) :
    (aux u x).coeff i = ↑(u ^ i) * x.coeff i := rfl

lemma hasOrder_aux (u : Rˣ) (hx : HasOrder x n) :
    HasOrder (aux u x) n :=
  hasOrder_iff.mpr fun _ h => by rw [coeff_aux, hx.coeff_eq_zero h, mul_zero]

lemma aux_C (u : Rˣ) (r : R) : aux u (C r) = C r := by
  ext i; rw [coeff_aux, C_apply, coeff_single]
  split <;> simp [*]

end RescaleAux

open RescaleAux in
/-- Substitute `X ↦ u * X` for a unit `u`. -/
def rescale (u : Rˣ) : R⸨X⸩ →ₐ[R] R⸨X⸩ where
  toFun := aux u
  map_zero' := by ext; rw [coeff_aux, coeff_zero, mul_zero]
  map_one' := aux_C u 1
  map_add' _ _ := by ext; simp only [coeff_add, coeff_aux, mul_add]
  commutes' := aux_C u
  map_mul' x y := by
    have hx := hasOrder_order x
    have hy := hasOrder_order y
    ext i
    rw [coeff_aux, hx.coeff_mul hy, (hasOrder_aux u hx).coeff_mul (hasOrder_aux u hy),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_aux, coeff_aux, mul_mul_mul_comm _ (x.coeff j), ← Units.val_mul,
      ← zpow_add, add_sub_cancel]

variable (u v : Rˣ)

@[simp]
lemma coeff_rescale (x : R⸨X⸩) (i : ℤ) :
    (rescale u x).coeff i = ↑(u ^ i) * x.coeff i := rfl

@[simp]
lemma rescale_single (i : ℤ) (r : R) :
    rescale u (single i r) = single i (↑(u ^ i) * r) := by
  ext; rw [coeff_rescale, coeff_single, coeff_single]
  split <;> simp [*]

lemma rescale_C (r : R) : rescale u (C r) = C r :=
  (rescale u).commutes r

@[simp]
lemma hasOrder_rescale_iff : HasOrder (rescale u x) n ↔ HasOrder x n := by
  simp only [hasOrder_iff, coeff_rescale, Units.mul_right_eq_zero]

lemma HasOrder.rescale (hx : HasOrder x n) : HasOrder (rescale u x) n :=
  RescaleAux.hasOrder_aux u hx

@[simp]
lemma rescale_one (x : R⸨X⸩) : rescale 1 x = x := by
  ext; simp

lemma rescale_mul (x : R⸨X⸩) :
    rescale (u*v) x = rescale u (rescale v x) := by
  ext; simp [mul_zpow, mul_assoc]

/-- Rescale as an algebra automorphism. -/
def rescaleEquiv (u : Rˣ) : R⸨X⸩ ≃ₐ[R] R⸨X⸩ where
  __ := rescale u
  invFun := rescale u⁻¹
  left_inv x := by change rescale u⁻¹ (rescale u x) = x; simp [← rescale_mul]
  right_inv x := by change rescale u (rescale u⁻¹ x) = x; simp [← rescale_mul]

@[simp]
lemma rescaleEquiv_apply (x : R⸨X⸩) :
    rescaleEquiv u x = rescale u x := rfl

@[simp]
lemma rescaleEquiv_symm : (rescaleEquiv u).symm = rescaleEquiv u⁻¹ :=
  AlgEquiv.ext fun _ => rfl

lemma rescale_injective : Function.Injective (rescale u) :=
  (rescaleEquiv u).injective

lemma rescale_coe (g : R⟦X⟧) :
    rescale u (g : R⸨X⸩) = PowerSeries.rescale (u : R) g := by
  ext i
  rw [coeff_rescale, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split
  · rw [mul_zero]
  · rw [PowerSeries.coeff_rescale, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
        Int.natAbs_of_nonneg (by omega)]

lemma rescale_expand (x : R⸨X⸩) :
    rescale u (expand e x) = expand e (rescale (u ^ (e : ℕ)) x) := by
  ext i
  rw [coeff_rescale, coeff_expand, coeff_expand]
  split
  · rw [coeff_rescale, ← zpow_natCast, ← zpow_mul, Int.mul_ediv_cancel' ‹_›]
  · rw [mul_zero]

lemma mapHom_rescale (f : R →+* S) (x : R⸨X⸩) :
    mapHom f (rescale u x) = rescale (Units.map (f : R →* S) u) (mapHom f x) := by
  ext; rw [coeff_mapHom, coeff_rescale, map_mul, coeff_rescale, ← map_zpow]
  rfl

end LaurentSeries
