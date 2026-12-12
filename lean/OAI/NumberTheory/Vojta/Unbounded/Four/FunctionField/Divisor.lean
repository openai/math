module

public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Orders

/-!
# Basic divisor API
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open Filter

variable {F : Type} [Field F] [Algebra K F]
variable {D E : Divisor F} {P : Place F} {x y : F}

theorem deg_apply (D : Divisor F) : deg D = ∑ P ∈ D.support, D P := rfl

theorem deg_eq_sum (D : Divisor F) {s : Finset (Place F)} (h : D.support ⊆ s) :
    deg D = ∑ P ∈ s, D P :=
  Finset.sum_subset h fun _ _ hP => Finsupp.notMem_support_iff.mp hP

@[simp] theorem deg_single (P : Place F) (n : ℤ) :
    deg (Finsupp.single P n) = n := Finsupp.degree_single P n

theorem single_le_divisor (h : 0 ≤ D) {n : ℤ} :
    Finsupp.single P n ≤ D ↔ n ≤ D P := by
  refine ⟨fun le => by simpa using le P, ?_⟩
  intro le Q
  by_cases e : Q = P
  · simpa [e]
  · rw [Finsupp.single_eq_of_ne e]
    exact h Q

theorem deg_nonneg (h : 0 ≤ D) : 0 ≤ deg D := Finset.sum_nonneg fun P _ => h P

theorem deg_mono (h : D ≤ E) : deg D ≤ deg E := by
  rw [← sub_nonneg, ← map_sub]
  exact deg_nonneg (sub_nonneg.mpr h)

theorem coeff_le_deg (h : 0 ≤ D) (P : Place F) : D P ≤ deg D := by
  rw [← deg_single P (D P)]
  exact deg_mono ((single_le_divisor h).mpr le_rfl)

theorem deg_eq_zero_iff (h : 0 ≤ D) : deg D = 0 ↔ D = 0 := by
  refine ⟨fun e => le_antisymm (fun P => (coeff_le_deg h P).trans e.le) h, ?_⟩
  rintro rfl
  exact map_zero _

theorem eq_of_le_of_deg_eq (h : D ≤ E) (e : deg D = deg E) : D = E := by
  rw [← sub_eq_zero, ← map_sub] at e
  have := (deg_eq_zero_iff (sub_nonneg.mpr h)).mp (by rwa [← neg_sub, map_neg, neg_eq_zero])
  exact (sub_eq_zero.mp this).symm

theorem deg_strictMono : StrictMono (deg (F := F)) :=
  fun _ _ h => lt_of_le_of_ne (deg_mono h.le) fun e => h.ne (eq_of_le_of_deg_eq h.le e)

theorem support_card_le_deg (h : 0 ≤ D) : (D.support.card : ℤ) ≤ deg D := by
  calc
    _ = ∑ _P ∈ D.support, (1 : ℤ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun P hp =>
      Int.add_one_le_iff.mpr (lt_of_le_of_ne' (h P) (Finsupp.mem_support_iff.mp hp))

theorem exists_coeff_pos (h : 0 < deg D) : ∃ P, 0 < D P := by
  by_contra! hn
  have hle : D ≤ 0 := hn
  exact (not_lt.mpr (by simpa using deg_mono hle)) h

theorem divisor_nonneg_induction {M : Divisor F → Prop} (zero : M 0)
    (add : ∀ D, 0 ≤ D → M D → ∀ P, M (D + Finsupp.single P 1)) :
    ∀ D, 0 ≤ D → M D := by
  intro D
  induction D using (measure (fun D : Divisor F => (deg D).toNat)).wf.induction with
  | h D ih =>
    intro hD
    rcases (deg_nonneg hD).eq_or_lt with he | hp
    · rwa [(deg_eq_zero_iff hD).mp he.symm]
    obtain ⟨P, hP⟩ := exists_coeff_pos hp
    let E := D - Finsupp.single P 1
    have hE : 0 ≤ E := sub_nonneg.mpr ((single_le_divisor hD).mpr (by omega))
    have lt : (deg E).toNat < (deg D).toNat := by
      rw [show deg E = _ from map_sub .., deg_single]
      omega
    simpa only [E, sub_add_cancel] using add E hE (ih E lt hE) P

theorem poles_nonneg (x : F) : 0 ≤ poles x := le_sup_right

theorem deg_poles (x : F) : deg (poles x) = fdeg x :=
  (Int.toNat_of_nonneg (deg_nonneg (poles_nonneg _))).symm

variable [FinitenessOfSupport] [IsCurve F]

theorem eventually_ord_eq_zero (x : F) : ∀ᶠ P : Place F in cofinite, P.ord x = 0 :=
  FinitenessOfSupport.finite x

theorem eventually_reg (x : F) : ∀ᶠ P : Place F in cofinite, P.Reg x :=
  (eventually_ord_eq_zero x).mono fun _ h => h.ge

theorem eventually_res_ne_zero (hx : x ≠ 0) :
    ∀ᶠ P : Place F in cofinite, P.res x ≠ 0 :=
  (eventually_ord_eq_zero x).mono fun P h => P.res_ne_zero_iff.mpr ⟨hx,h⟩

@[simp] theorem divs_apply (x : F) (P : Place F) : divs x P = P.ord x :=
  Classical.epsilon_spec (p := fun D : Divisor F => ∀ P, D P = P.ord x)
    ⟨Finsupp.ofSupportFinite _ (FinitenessOfSupport.finite x), fun _ => rfl⟩ P

@[simp] theorem divs_algebraMap (a : K) :
    divs (algebraMap K F a) = 0 := Finsupp.ext fun _ => by simp

@[simp] theorem divs_zero : divs (0 : F) = 0 := by simpa using divs_algebraMap (F := F) 0

@[simp] theorem divs_one : divs (1 : F) = 0 := by simpa using divs_algebraMap (F := F) 1

theorem divs_mul (hx : x ≠ 0) (hy : y ≠ 0) : divs (x * y) = divs x + divs y :=
  Finsupp.ext fun _ => by simp [Place.ord_mul _ hx hy]

@[simp] theorem divs_neg (x : F) : divs (-x) = divs x :=
  Finsupp.ext fun _ => by simp

@[simp] theorem divs_inv (x : F) : divs x⁻¹ = -divs x :=
  Finsupp.ext fun _ => by simp

theorem divs_div (hx : x ≠ 0) (hy : y ≠ 0) : divs (x / y) = divs x - divs y := by
  rw [div_eq_mul_inv, divs_mul hx (inv_ne_zero hy), divs_inv, sub_eq_add_neg]

theorem divs_pow (x : F) (n : ℕ) : divs (x ^ n) = n • divs x :=
  Finsupp.ext fun _ => by simp [Place.ord_pow]

theorem divs_zpow (x : F) (n : ℤ) : divs (x ^ n) = n • divs x :=
  Finsupp.ext fun _ => by simp [Place.ord_zpow]

theorem poles_apply (x : F) (P : Place F) : poles x P = max (-P.ord x) 0 := by
  simp [poles]

theorem poles_apply_of_neg (h : P.ord x < 0) : poles x P = -P.ord x := by
  rw [poles_apply, max_eq_left (neg_nonneg.mpr h.le)]

@[simp] theorem poles_apply_eq_zero : poles x P = 0 ↔ P.Reg x := by
  rw [poles_apply, max_eq_right_iff, neg_nonpos]

@[simp] theorem poles_apply_pos : 0 < poles x P ↔ P.ord x < 0 := by
  simp [poles_apply]

@[simp] theorem poles_algebraMap (a : K) : poles (algebraMap K F a) = 0 := by simp [poles]

@[simp] theorem poles_zero : poles (0 : F) = 0 := by simp [poles]

@[simp] theorem poles_one : poles (1 : F) = 0 := by simp [poles]

@[simp] theorem poles_neg (x : F) : poles (-x) = poles x := by simp [poles]

theorem poles_inv (x : F) : poles x⁻¹ = poles x + divs x := by
  simp [poles, sup_add, sup_comm]

omit [FinitenessOfSupport] [IsCurve F] in
theorem poles_le_iff (hD : 0 ≤ D) : poles x ≤ D ↔ - divs x ≤ D := by
  simp [poles, hD]

theorem poles_add_le (x y : F) : poles (x + y) ≤ poles x ⊔ poles y := by
  have h : 0 ≤ poles x ⊔ poles y := (poles_nonneg x).trans le_sup_left
  by_cases hxy : x + y = 0
  · simpa [hxy]
  rw [poles_le_iff h]
  intro P
  rw [Finsupp.neg_apply, divs_apply, Finsupp.sup_apply, poles_apply, poles_apply]
  have := P.min_ord_le hxy
  omega

theorem poles_mul_le (x y : F) : poles (x * y) ≤ poles x + poles y := by
  have h := add_nonneg (poles_nonneg x) (poles_nonneg y)
  by_cases hxy : x * y = 0
  · simpa [hxy]
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hxy
  rw [poles_le_iff h, divs_mul hx hy, neg_add]
  exact add_le_add le_sup_left le_sup_left

@[simp] theorem poles_add_C (x : F) (a : K) :
    poles (x + algebraMap K F a) = poles x := by
  have le (y : F) (b : K) : poles (y + algebraMap K F b) ≤ poles y :=
    (poles_add_le y (algebraMap K F b)).trans (sup_le le_rfl (by rw [poles_algebraMap]; exact poles_nonneg _))
  refine le_antisymm (le x a) ?_
  simpa using le (x + algebraMap K F a) (-a)

@[simp] theorem poles_sub_C (x : F) (a : K) :
    poles (x - algebraMap K F a) = poles x := by
  rw [sub_eq_add_neg, ← map_neg, poles_add_C]

theorem poles_C_mul {a : K} (ha : a ≠ 0) (x : F) :
    poles (algebraMap K F a * x) = poles x :=
  Finsupp.ext fun P => by simp [poles_apply, P.ord_C_mul ha]

theorem poles_pow (x : F) (n : ℕ) : poles (x ^ n) = n • poles x :=
  Finsupp.ext fun P => by
    rw [poles_apply, P.ord_pow, Finsupp.smul_apply, poles_apply, nsmul_eq_mul,
      mul_max_of_nonneg _ _ (Int.natCast_nonneg n), mul_zero, mul_neg]

end OAI.NumberTheory.Vojta.Unbounded.Four
