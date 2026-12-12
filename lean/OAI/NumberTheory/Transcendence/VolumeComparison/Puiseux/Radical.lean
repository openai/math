module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Binomial
public import Mathlib.RingTheory.HahnSeries.Summable

/-!
# Substitution and radicals

Periods *p-adic Schanuel* (especially §10.3), *Arithmetic estimates*.

We only need substitution of a PS into an argument supported on
positive exponents (coordinatewise nonnegative, at least one
strict at each monomial). The substitution hom follows the
design of Mathlib's Hahn series `HEval` (Scott Carnahan, for linear
orders), using summable families to help construct and multiply,
though we use total degree and a short sum-by-fibers argument.

The radical is a bundled unit, convenient for signed powers, and we
give the local estimates in terms of `Puiseux.Bill`, particularly
tracking the small archimedean cost even for large root orders.
The simpler finite-place part also applies to power series other
than binomials.

For the design and small code similarities adapting HEval, notice:

    Copyright (c) 2024 Scott Carnahan. All rights reserved.
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: Scott Carnahan
-/

public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

open HahnSeries Filter

variable {J K : Type} [Field K]

@[expose]
def Based (f : Puiseux J K) : Prop := ∀ i ∈ f.support, 0 < i

@[expose]
def Aground (f : Puiseux J K) : Prop := ∀ i ∈ f.support, 0 ≤ i

variable {f g : Puiseux J K}

lemma Based.aground (hf : Based f) : Aground f := fun i hi => (hf i hi).le

lemma based_zero : Based (0 : Puiseux J K) := by simp [Based]

lemma based_single {i : J → ℤ} {x : K} (hi : 0 < i) :
    Based (single i x) := by
  intro a ha
  by_cases h : a = i
  · rwa [h]
  · simp [h] at ha

lemma Based.add (hf : Based f) (hg : Based g) : Based (f+g) :=
  fun _ h => (support_add_subset f g h).elim (hf _) (hg _)

lemma Based.neg (hf : Based f) : Based (-f) :=
  fun _ h => hf _ (support_neg_subset _ h)

lemma Based.mul (hf : Based f) (hg : Aground g) : Based (f*g) := by
  intro i hi
  obtain ⟨a,ha,b,hb,rfl⟩ := support_mul_subset hi
  exact add_pos_of_pos_of_nonneg (hf a ha) (hg b hb)

lemma aground_zero : Aground (0 : Puiseux J K) := by simp [Aground]

lemma aground_single {i : J → ℤ} {x : K} (hi : 0 ≤ i) :
    Aground (single i x) := by
  intro a ha
  by_cases h : a = i
  · rwa [h]
  · simp [h] at ha

lemma Aground.add (hf : Aground f) (hg : Aground g) : Aground (f+g) :=
  fun _ h => (support_add_subset f g h).elim (hf _) (hg _)

lemma Aground.neg (hf : Aground f) : Aground (-f) :=
  fun _ h => hf _ (support_neg_subset _ h)

lemma Aground.mul (hf : Aground f) (hg : Aground g) : Aground (f*g) := by
  intro i hi
  obtain ⟨a,ha,b,hb,rfl⟩ := support_mul_subset hi
  exact add_nonneg (hf a ha) (hg b hb)

lemma Based.mul_left (hg : Based g) (hf : Aground f) : Based (f*g) :=
  mul_comm g f ▸ hg.mul hf

lemma aground_C (x : K) : Aground (C x : Puiseux J K) := aground_single le_rfl

lemma aground_one : Aground (1 : Puiseux J K) := by simpa using aground_C (J := J) (1 : K)

lemma Aground.pow (hf : Aground f) (n : ℕ) : Aground (f^n) := by
  induction n with
  | zero => simpa using aground_one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma based_sum {ι : Type*} {s : Finset ι} {F : ι → Puiseux J K}
    (h : ∀ i ∈ s, Based (F i)) : Based (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => Based.add) based_zero h

lemma aground_prod {ι : Type*} {s : Finset ι} {F : ι → Puiseux J K}
    (h : ∀ i ∈ s, Aground (F i)) : Aground (∏ i ∈ s, F i) :=
  Finset.prod_induction _ _ (fun _ _ => Aground.mul) aground_one h

variable [Fintype J]

lemma Based.total (hf : Based f) (n : ℕ) :
    ∀ i ∈ (f^n).support, (n:ℤ) ≤ ∑ j, i j := by
  induction n with
  | zero =>
    intro i hi
    simpa only [Nat.cast_zero] using
      (Finset.sum_nonneg (fun j _ => hf.aground.pow 0 i hi j))
  | succ n ih =>
    rw [pow_succ]
    intro i hi
    obtain ⟨a,ha,b,hb,rfl⟩ := support_mul_subset hi
    rw [Nat.cast_succ, show ∑ j, (a+b) j = _ from Finset.sum_add_distrib]
    have hb' := hf b hb
    refine add_le_add (ih a ha) (show 0 < ∑ j, b j from
      Finset.sum_pos' (fun _ _ => hb'.le _) ?_)
    by_contra! h
    exact hb'.not_ge (fun j => h j (Finset.mem_univ j))

/-! ### Substitution -/

private def steps (hf : Based f) : SummableFamily (J → ℤ) K ℕ where
  toFun n := f ^ n
  isPWO_iUnion_support' := by
    -- As for Puiseux.ofCoeff
    refine (Set.IsPWO.pi (s := fun _ => Set.Ici 0) fun _ =>
      Set.IsWF.isPWO bddBelow_Ici.wellFoundedOn_lt).mono ?_
    exact Set.iUnion_subset fun n i hi j _ => hf.aground.pow n i hi j
  finite_co_support' i := (Set.finite_Iic (∑ j, i j).toNat).subset fun n hn =>
    Int.toNat_le_toNat (hf.total n i hn) |>.trans' (by simp)

private def wave (hf : Based f) (p : PowerSeries K) : SummableFamily (J → ℤ) K ℕ :=
  SummableFamily.smulFamily (fun n => PowerSeries.coeff n p) (steps hf)

private lemma wave_apply (hf : Based f) (p : PowerSeries K) (n) :
    wave hf p n = C (PowerSeries.coeff n p) * f ^ n := by
  change PowerSeries.coeff n p • (f^n) = _
  rw [Algebra.smul_def, HahnSeries.algebraMap_apply]; rfl

omit [Fintype J] in
lemma hsum_regroup {ι κ : Type}
    (s : SummableFamily (J → ℤ) K ι) (t : SummableFamily (J → ℤ) K κ)
    (φ : κ → ι) (fiber : ι → Finset κ)
    (maps : ∀ i a, a ∈ fiber i → φ a = i)
    (covers : ∀ a, t a ≠ 0 → a ∈ fiber (φ a))
    (row : ∀ i, s i = ∑ a ∈ fiber i, t a) :
    s.hsum = t.hsum := by
  -- From Puiseux.Load (regroup), itself adapted from the previous lemma here.
  classical
  ext r
  let h := (s.finite_co_support r).union ((t.finite_co_support r).image φ)
  rw [SummableFamily.coeff_hsum_eq_sum_of_subset (t := h.toFinset)
        (fun i hi => h.mem_toFinset.mpr (Or.inl hi)),
      SummableFamily.coeff_hsum_eq_sum_of_subset (t := h.toFinset.biUnion fiber),
      Finset.sum_biUnion]
  · simp_rw [row, coeff_sum]
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun a hi hj =>
      hij ((maps _ _ hi).symm.trans (maps _ _ hj))
  · intro a ha
    exact Finset.mem_biUnion.mpr ⟨φ a, h.mem_toFinset.mpr
      (Or.inr (Set.mem_image_of_mem _ ha)), covers a (by
        intro e
        exact ha (by simp [e]))⟩

private lemma wave_C (hf : Based f) (x : K) :
    (wave hf (PowerSeries.C x)).hsum = C x := by
  ext
  rw [SummableFamily.coeff_hsum, finsum_eq_single _ 0]
  · simp [wave_apply]
  · intro n hn
    simp [wave_apply, PowerSeries.coeff_C, hn]

/-- Substitute `f` into a power series. -/
def plunge (hf : Based f) : PowerSeries K →ₐ[K] Puiseux J K where
  toFun p := (wave hf p).hsum
  map_zero' := by simpa using wave_C hf 0
  map_one' := by simpa using wave_C hf 1
  map_add' p q := by
    rw [← SummableFamily.hsum_add]
    exact congrArg SummableFamily.hsum (SummableFamily.ext fun n => by
      rw [SummableFamily.add_apply, wave_apply, wave_apply, wave_apply,
        map_add, map_add, add_mul])
  map_mul' p q := by
    rw [← SummableFamily.hsum_mul]
    refine hsum_regroup _ _ (fun a => a.1 + a.2) Finset.HasAntidiagonal.antidiagonal
      (fun _ _ => Finset.HasAntidiagonal.mem_antidiagonal.mp)
      (fun _ _ => Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl) (fun n => ?_)
    rw [wave_apply, PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p' hp' => ?_
    change _ = wave hf p p'.1 * wave hf q p'.2
    rw [wave_apply, wave_apply, map_mul,
      ← Finset.HasAntidiagonal.mem_antidiagonal.mp hp', pow_add, mul_mul_mul_comm]
  commutes' r := wave_C hf r

@[simp] lemma plunge_C (hf : Based f) (x : K) :
    plunge hf (PowerSeries.C x) = C x :=
  wave_C ..

@[simp] lemma plunge_X (hf : Based f) :
    plunge hf PowerSeries.X = f := by
  ext i
  change ((wave hf _).hsum).coeff i = _
  rw [SummableFamily.coeff_hsum, finsum_eq_single _ 1]
  · simp [wave_apply]
  · intro n hn
    simp [wave_apply, PowerSeries.coeff_X, hn]

lemma plunge_soon (hf : Based f) (p : PowerSeries K) (i : J → ℤ) :
    ∀ᶠ n in atTop,
      (∑ k ∈ Finset.range n, C (PowerSeries.coeff k p) * f ^ k).coeff i =
        (plunge hf p).coeff i := by
  let s := wave hf p
  obtain ⟨n, hn⟩ := (s.finite_co_support i).bddAbove
  filter_upwards [eventually_gt_atTop n] with m hm
  simp_rw [← wave_apply hf, coeff_sum]
  exact (SummableFamily.coeff_hsum_eq_sum_of_subset
    (fun _ h => Finset.mem_range.mpr ((hn h).trans_lt hm))).symm

lemma plunge_aground (hf : Based f) (p : PowerSeries K) : Aground (plunge hf p) := by
  intro i hi
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp
    (SummableFamily.support_hsum_subset (s := wave hf p) hi)
  rw [wave_apply] at hn
  exact ((aground_C _).mul (hf.aground.pow n)) i hn

lemma plunge_based (hf : Based f) (p : PowerSeries K) :
    Based (plunge hf p - C (PowerSeries.constantCoeff p)) := by
  obtain ⟨q,hq⟩ : PowerSeries.X ∣ p - PowerSeries.C (PowerSeries.constantCoeff p) := by
    rw [PowerSeries.X_dvd_iff]; simp
  rw [← plunge_C hf, ← map_sub, hq, map_mul, plunge_X]
  exact hf.mul (plunge_aground hf q)

lemma plunge_rescale (hf : Based f) (p : PowerSeries K) (x : K) :
    plunge hf (PowerSeries.rescale x p) =
      plunge (hf.mul_left (aground_C x)) p := by
  ext i
  obtain ⟨n,h₁,h₂⟩ := ((plunge_soon hf (PowerSeries.rescale x p) i).and
    (plunge_soon (hf.mul_left (aground_C x)) p i)).exists
  rw [← h₁, ← h₂]
  apply congrArg (fun f : Puiseux J K => f.coeff i)
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [PowerSeries.coeff_rescale, mul_comm _ (PowerSeries.coeff _ p),
    map_mul, map_pow, mul_pow, mul_assoc]

variable [CharZero K]

private def rplunge (hf : Based f) : Multiplicative ℚ →* Puiseux J K where
  toFun q := plunge hf (PowerSeries.binomialSeries K q.toAdd)
  map_one' := by simp
  map_mul' _ _ := by simp

open Classical in
/-- Formal N-th root of `1+f` when `f` has positive exponents. -/
def radical (N : ℕ) (f : Puiseux J K) : (Puiseux J K)ˣ :=
  if hf : Based f then
    (rplunge hf).toHomUnits (.ofAdd (1/N : ℚ))
  else 1

lemma radical_zpow (hf : Based f) (N : ℕ) (j : ℤ) :
    ↑(radical N f ^ j) =
      plunge hf (PowerSeries.binomialSeries K ((j:ℚ)/N)) := by
  rw [radical, dite_eq_left hf, ← map_zpow, show (j:ℚ)/N = j • (1/N:ℚ) by
    rw [zsmul_eq_mul, ← mul_div_assoc, mul_one]]
  rfl

lemma radical_eq (hf : Based f) (N : ℕ) :
    ↑(radical N f) =
      plunge hf (PowerSeries.binomialSeries K (1/(N:ℚ))) := by
  simpa only [zpow_one, Int.cast_one] using radical_zpow hf N 1

variable {N : ℕ}

lemma radical_pow [NeZero N] (hf : Based f) :
    (radical N f : Puiseux J K) ^ N = 1 + f := by
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, radical_zpow hf,
    Int.cast_natCast, div_self (by exact_mod_cast NeZero.ne N), ← Nat.cast_one,
    PowerSeries.binomialSeries_nat, pow_one, map_add, map_one, plunge_X]

lemma radical_based (N : ℕ) (hf : Based f) :
    Based ((radical N f : Puiseux J K) - 1) := by
  simpa only [radical_eq hf, PowerSeries.binomialSeries_constantCoeff, map_one] using
    plunge_based hf (PowerSeries.binomialSeries K (1/(N:ℚ)))

lemma radical_aground (N : ℕ) (f : Puiseux J K) (j : ℤ) :
    Aground ((radical N f ^ j : (Puiseux J K)ˣ) : Puiseux J K) := by
  by_cases hf : Based f
  · rw [radical_zpow hf]; exact plunge_aground hf _
  rw [radical, dite_eq_right hf, one_zpow]; exact aground_one

/-! ### Costs -/

open Real Arith

variable {e : J → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v}
    {h : J → ℝ} {b c : ℝ}

omit [CharZero K] in
lemma bill_term {x : K} (H : Bill e v σ h 0 b f)
    (i : ℕ) (hx : ‖σ x‖ ≤ exp (c - i*b)) :
    Bill e v σ h 0 c (C x * f^i) := by
  simpa using (bill_C hx).mul (H.pow i)

omit [CharZero K] in
lemma bill_partial_finite (H : Bill e v σ h 0 b f)
    (p : PowerSeries K) (hv : v ≠ none)
    (hp : ∀ i, ‖σ (PowerSeries.coeff i p)‖ ≤ exp (c - i*b)) (n : ℕ) :
    Bill e v σ h 0 c
      (∑ i ∈ Finset.range n, C (PowerSeries.coeff i p) * f^i) :=
  bill_sum (fun i _ => bill_term H i (hp i)) (fun h => (hv h).elim) (fun _ _ _ => le_rfl)

/- Finite places: simple substitution cost. -/
omit [CharZero K] in
lemma Bill.plunge_finite (H : Bill e v σ h 0 b f)
    (hf : Based f) (p : PowerSeries K) (hv : v ≠ none)
    (hp : ∀ i, ‖σ (PowerSeries.coeff i p)‖ ≤ exp (c - i*b)) :
    Bill e v σ h 0 c (plunge hf p) :=
  bill_closed (Eventually.of_forall (bill_partial_finite H p hv hp)) (plunge_soon hf p)

lemma fee_tail {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∑ i ∈ Finset.range n, exp (((i+1:ℕ):ℝ) * (-a)) ≤ 1 / a := by
  rw [le_div_iff₀ ha, Finset.sum_mul]
  let f (i : ℕ) := exp (i * (-a))
  calc
    _ ≤ ∑ i ∈ Finset.range n, (f i - f (i+1)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      change f (i+1) * a ≤ _
      rw [le_sub_iff_add_le, ← mul_add_one]
      refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le).trans ?_
      unfold f
      rw [← exp_add, Nat.cast_add_one, add_mul, one_mul, neg_add_cancel_right]
    _ ≤ _ := by
      rw [Finset.sum_range_sub']
      exact (sub_le_self _ (exp_pos _).le).trans (by simp [f])

private lemma radical_fee {a w : ℝ} (ha : 0 < a) (hw : 0 < w) (n : ℕ) :
    ∑ i ∈ Finset.range n, exp ((if i = 0 then 0 else log w) + i*(-a)) ≤
      exp (w / a) := by
  cases n with
  | zero => simpa using (exp_pos _).le
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, ite_false, ite_true, Nat.cast_zero, zero_mul,
      add_zero, exp_zero, exp_add, exp_log hw, ← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left (fee_tail ha n) hw.le) le_rfl).trans
      (by rw [mul_one_div]; exact add_one_le_exp _)

variable [NeZero N]

lemma bill_partial_radical (H : Bill e v σ h 0 b f)
    {j : ℤ} (hj : |j| ≤ 1) {a : ℝ} (ha : 0 < a)
    (arch : v = none → b ≤ -a) (fin : v ≠ none → b ≤ -(2 * wild v N)) (n : ℕ) :
    Bill e v σ h 0 (infinity v / N / a)
      (∑ i ∈ Finset.range n, C (PowerSeries.coeff i
        (PowerSeries.binomialSeries K ((j:ℚ)/N))) * f^i) := by
  by_cases hv : v = none
  · subst v
    rw [infinity_none]
    have hw : 0 < 1 / (N:ℝ) := one_div_pos.mpr (by exact_mod_cast NeZero.pos N)
    refine bill_sum (fun i _ => bill_term (H.mono_b (arch rfl)) i ?_)
      (fun _ => radical_fee ha hw n) (fun h => (h rfl).elim)
    rw [add_sub_cancel_right, PowerSeries.binomialSeries_coeff, Rat.smul_def,
      mul_one, map_ratCast]
    split
    · subst i; simp
    · rename_i hi
      rw [exp_log hw]; exact norm_choose_small N j hj i (Nat.pos_of_ne_zero hi)
  · refine bill_partial_finite (H.mono_b (fin hv)) _ hv (fun i => ?_) n
    rw [PowerSeries.binomialSeries_coeff, Rat.smul_def, mul_one, map_ratCast]
    refine (choose_bound v N j i).trans ?_
    rw [infinity, ite_eq_right hv, zero_mul, zero_div, zero_div,
      zero_add, mul_neg, zero_sub, neg_neg, mul_comm _ (i:ℝ)]

lemma Bill.radical_fee (H : Bill e v σ h 0 b f) (hf : Based f)
    {j : ℤ} (hj : |j| ≤ 1) {a : ℝ} (ha : 0 < a)
    (arch : v = none → b ≤ -a) (fin : v ≠ none → b ≤ -(2 * wild v N)) :
    Bill e v σ h 0 (infinity v / N / a) ↑(radical N f ^ j) := by
  rw [radical_zpow hf]
  exact bill_closed
    (Eventually.of_forall (bill_partial_radical H hj ha arch fin)) (plunge_soon hf _)

private lemma radical_aux (H : Bill e v σ h 0 (-10 * wild v N) f) (hf : Based f)
    (j : ℤ) (hj : |j| ≤ 1) :
    Bill e v σ h 0 (infinity v / N) ↑(radical N f ^ j) := by
  simpa only [div_one] using H.radical_fee (N := N) hf hj one_pos
    (fun h => by rw [h, wild_none]; norm_num)
    (fun _ => by linarith only [wild_nonneg v N])

lemma Bill.radical (H : Bill e v σ h 0 (-10 * wild v N) f) (hf : Based f) :
    Bill e v σ h 0 (infinity v / N) ↑(Puiseux.radical N f) := by
  simpa using radical_aux H hf 1 (by decide)

lemma Bill.radical_inv (H : Bill e v σ h 0 (-10 * wild v N) f) (hf : Based f) :
    Bill e v σ h 0 (infinity v / N) ↑(Puiseux.radical N f)⁻¹ := by
  simpa using radical_aux H hf (-1) (by decide)

end OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
