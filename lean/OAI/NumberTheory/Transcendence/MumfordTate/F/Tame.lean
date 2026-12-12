module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.IntegralSlope
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Binomial
import OAI.NumberTheory.Transcendence.Curves.Taylor.Lift

/-!
# Integral splitting over a punctured disk

Ingredient for paper 1 §F.8 (good étale models of label covers), to be
applied **after** a Kummer substitution giving a splitting on the
generic fiber.

Let O be the integers of K=Cp. For finite étale A over O((z)),
splitting over K((z)), the images of elements of A on each branch lie
in O((z)).

We prove the needed integrality criterion using logarithmic Hasse
derivatives. Here we use as hypothesis, rather than splitting, a
family of evaluations with a bounded denominator on their sums (as
will follow from splitting in our application). Taking powers
then gives integrality of the constant terms whenever all evaluations
are regular. Log Hasse derivatives, which preserve A by étaleness,
recover all higher coefficients this way.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.F

open LaurentSeries HahnSeries
open scoped PowerSeries

/-! ## Scaling by a series -/

namespace LogHasse

variable {R S : Type*} [CommRing R] [CommRing S]

def flip (x : (R⟦X⟧)⸨X⸩) : (R⸨X⸩)⟦X⟧ :=
  PowerSeries.mk (fun j => HahnSeries.map x (PowerSeries.coeff j))

lemma coeff_flip (x : (R⟦X⟧)⸨X⸩) (i : ℤ) (j : ℕ) :
    (PowerSeries.coeff j (flip x)).coeff i = PowerSeries.coeff j (x.coeff i) := by
  rw [flip, PowerSeries.coeff_mk]
  rfl

lemma order_flip (x : (R⟦X⟧)⸨X⸩) (j : ℕ) :
    HasOrder (PowerSeries.coeff j (flip x)) x.order := by
  rw [hasOrder_iff]
  intro i hi
  rw [coeff_flip, coeff_eq_zero_of_lt_order hi, map_zero]

def flipHom : (R⟦X⟧)⸨X⸩ →+* (R⸨X⸩)⟦X⟧ where
  toFun := flip
  map_zero' := by ext; simp [coeff_flip]
  map_add' x y := by ext; simp [coeff_flip]
  map_one' := by
    ext j i
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp only [coeff_flip, coeff_one, PowerSeries.coeff_one, hi, hj, ite_true,
        ite_false, map_zero, coeff_zero]
  map_mul' x y := by
    ext j i
    rw [coeff_flip, (hasOrder_order x).coeff_mul (hasOrder_order y), map_sum,
        PowerSeries.coeff_mul, coeff_sum]
    simp_rw [PowerSeries.coeff_mul, (order_flip x _).coeff_mul (order_flip y _), coeff_flip]
    rw [Finset.sum_comm]

/-- Substitute z ↦ z u(T). -/
def scale (u : R⟦X⟧ˣ) : R⸨X⸩ →+* (R⸨X⸩)⟦X⟧ :=
  flipHom.comp ((rescale u).toRingHom.comp (mapHom PowerSeries.C))

lemma coeff_scale (u : R⟦X⟧ˣ) (x : R⸨X⸩) (i : ℤ) (j : ℕ) :
    (PowerSeries.coeff j (scale u x)).coeff i =
      PowerSeries.coeff j (u ^ i).val * x.coeff i := by
  change (PowerSeries.coeff j (flip (rescale u (mapHom PowerSeries.C x)))).coeff i = _
  rw [coeff_flip, coeff_rescale, coeff_mapHom, PowerSeries.coeff_mul_C]

lemma order_scale (u : R⟦X⟧ˣ) {x : R⸨X⸩} {k : ℤ} (h : HasOrder x k) (j : ℕ) :
    HasOrder (PowerSeries.coeff j (scale u x)) k := by
  rw [hasOrder_iff]
  intro i hi
  rw [coeff_scale, h.coeff_eq_zero hi, mul_zero]

lemma constant_scale {u : R⟦X⟧ˣ} (hu : PowerSeries.constantCoeff u.val = 1) (x : R⸨X⸩) :
    PowerSeries.constantCoeff (scale u x) = x := by
  let f : R⟦X⟧ˣ →* Rˣ := Units.map PowerSeries.constantCoeff.toMonoidHom
  have hf : f u = 1 := Units.ext hu
  ext i
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_scale,
      PowerSeries.coeff_zero_eq_constantCoeff]
  change (f (u^i)).val * _ = _
  rw [map_zpow, hf, one_zpow, Units.val_one, one_mul]

lemma scale_single (u : R⟦X⟧ˣ) (i : ℤ) (r : R) :
    scale u (single i r) =
      PowerSeries.map C (u ^ i).val * PowerSeries.C (single i r) := by
  ext j k
  rw [coeff_scale, PowerSeries.coeff_mul_C, PowerSeries.coeff_map, coeff_mul_single]
  change _ = (single (0 : ℤ) _).coeff (k-i) * r
  rw [coeff_single, coeff_single, sub_eq_zero]
  split
  · subst k; rfl
  · rw [mul_zero, zero_mul]

lemma scale_C (u : R⟦X⟧ˣ) (r : R) : scale u (C r) = PowerSeries.C (C r) := by
  rw [show C r = single (0 : ℤ) r by rfl, scale_single, zpow_zero,
      Units.val_one, map_one, one_mul]

lemma map_scale (f : R →+* S) {u : R⟦X⟧ˣ} {v : S⟦X⟧ˣ}
    (h : PowerSeries.map f u.val = v.val) (x : R⸨X⸩) :
    PowerSeries.map (mapHom f) (scale u x) = scale v (mapHom f x) := by
  have hu : Units.map (PowerSeries.map f).toMonoidHom u = v := Units.ext h
  ext j i
  rw [PowerSeries.coeff_map, coeff_mapHom, coeff_scale, coeff_scale, coeff_mapHom, map_mul,
      ← PowerSeries.coeff_map, ← hu, ← map_zpow]
  rfl

def binomialUnit (R : Type*) [CommRing R] : R⟦X⟧ˣ :=
  (show IsUnit (PowerSeries.X + 1 : R⟦X⟧) by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp).unit

lemma val_binomialUnit : (binomialUnit R).val = PowerSeries.X + 1 := rfl

/-- Substitute z ↦ z (1+T). -/
def taylor (R : Type*) [CommRing R] : R⸨X⸩ →+* (R⸨X⸩)⟦X⟧ :=
  scale (binomialUnit R)

lemma constant_taylor (x : R⸨X⸩) : PowerSeries.constantCoeff (taylor R x) = x :=
  constant_scale (by simp [val_binomialUnit]) _

lemma coeff_taylor (x : R⸨X⸩) (i j : ℕ) :
    (PowerSeries.coeff j (taylor R x)).coeff i =
      (i.choose j : R) * x.coeff i := by
  rw [taylor, coeff_scale, zpow_natCast, Units.val_pow_eq_pow_val, val_binomialUnit,
      ← Polynomial.coeff_X_add_one_pow, ← Polynomial.coeff_coe]
  simp

lemma order_taylor {x : R⸨X⸩} (h : HasOrder x 0) (j : ℕ) :
    HasOrder (PowerSeries.coeff j (taylor R x)) j := by
  rw [hasOrder_iff]
  intro i hi
  by_cases hi' : i < 0
  · exact (order_scale (binomialUnit R) h j).coeff_eq_zero hi'
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi')
    rw [coeff_taylor, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

lemma map_taylor (f : R →+* S) (x : R⸨X⸩) :
    PowerSeries.map (mapHom f) (taylor R x) = taylor S (mapHom f x) :=
  map_scale f (by simp [val_binomialUnit]) x

end LogHasse

/-! ## Integrality from moments -/

lemma constant_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.map f x) = f (PowerSeries.constantCoeff x) := by
  simp_rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map]

section

variable {K : Type*} [NormedField K] [CharZero K]
variable {I : Type*} [Fintype I]

lemma norm_le_one_of_bounded_moments (x : I → K) (M : ℝ)
    (h : ∀ n : ℕ, ‖∑ i, x i ^ n‖ ≤ M) (i : I) : ‖x i‖ ≤ 1 := by
  classical
  have aux (s : Finset K) :
      ∃ C : ℝ, ∀ n : ℕ, ‖∑ j, (∏ a ∈ s, (x j - a)) * x j ^ n‖ ≤ C := by
    induction s using Finset.induction_on with
    | empty => exact ⟨M, by simpa using h⟩
    | @insert a s ha ih =>
      obtain ⟨C, hC⟩ := ih
      refine ⟨C + ‖a‖ * C, fun n => ?_⟩
      let w j := ∏ b ∈ s, (x j - b)
      have he (j) :
          (∏ b ∈ insert a s, (x j - b)) * x j ^ n =
            w j * x j ^ (n+1) - a * (w j * x j ^ n) := by
        rw [Finset.prod_insert ha]; unfold w; ring
      simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum]
      refine (norm_sub_le ..).trans (add_le_add (hC _) ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  let s := (Finset.univ.image x).erase (x i)
  obtain ⟨C, hC⟩ := aux s
  let w := ∏ a ∈ s, (x i - a)
  let t := Finset.univ.filter (fun j => x j = x i)
  let d : K := t.card * w
  have hd : 0 < ‖d‖ := by
    refine norm_pos_iff.mpr (mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr ?_))
    · exact_mod_cast (Finset.card_pos.mpr (show t.Nonempty from ⟨i, by simp [t]⟩)).ne'
    · exact fun a ha => sub_ne_zero.mpr (Finset.mem_erase.mp ha).1.symm
  by_contra! hbad
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖d‖) hbad
  have he (j) :
      (∏ a ∈ s, (x j - a)) * x j ^ n =
        if x j = x i then w * x i ^ n else 0 := by
    split
    · rw [‹x j = _›]
    · rw [Finset.prod_eq_zero (show x j ∈ s by simp [s, *]) (sub_self _), zero_mul]
  specialize hC n
  simp_rw [he, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hC
  rw [norm_mul, norm_pow] at hC
  exact (div_lt_iff₀' hd).mp hn |>.not_ge hC

end

/-! ## Integrality on étale splitting branches -/

open Arith.Local

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
variable {A : Type} [CommRing A]

namespace Tame

variable [Algebra (Integers p)⸨X⸩ A] [Algebra.Etale (Integers p)⸨X⸩ A]

local notation "O" => Integers p
local notation "K" => ℂ_[p]

open LogHasse Curves

omit [Fintype I] in
/-- The Hasse derivatives lift to A, in all evaluations simultaneously. -/
lemma raise (x : I → Sol (includeLS p) A) (a : A) (j : ℕ) :
    ∃ b : A, ∀ i, x i b = PowerSeries.coeff j (taylor K (x i a)) := by
  let f := algebraMap O⸨X⸩ A
  obtain ⟨l, hl, hl0⟩ := Taylor.exists_lift
    ((PowerSeries.map f).comp (taylor O)) (RingHom.id A)
    (fun r => by simp [constant_map, constant_taylor, f])
  refine ⟨PowerSeries.coeff j (l a), fun i => ?_⟩
  let g := (x i).toRingHom
  have he : (PowerSeries.map g).comp l = (taylor K).comp g := by
    refine Taylor.ext O⸨X⸩ (fun r => ?_) (fun b => by simp [constant_map, constant_taylor, hl0])
    have hm : g.comp f = includeLS p := RingHom.ext (x i).commutes
    rw [RingHom.comp_apply, hl, RingHom.comp_apply, RingHom.comp_apply,
        ← RingHom.comp_apply, ← PowerSeries.map_comp, hm,
        show g (algebraMap _ _ r) = _ from (x i).commutes r]
    exact map_taylor _ _
  simpa only [RingHom.comp_apply, PowerSeries.coeff_map] using!
    congrArg (PowerSeries.coeff j) (DFunLike.congr_fun he a)

lemma integral (x : I → Sol (includeLS p) A) (M : ℝ)
    (h : ∀ a : A, ‖(∑ i, x i a).coeff 0‖ ≤ M)
    (i : I) (a : A) : GaussLE (x i a) 1 := by
  have ιmono (k : ℤ) : includeLS p (single k 1) = single k 1 := by
    unfold includeLS
    rw [mapHom_single, map_one]
  have clead (b : A) (k : ℤ) (hb : ∀ l, HasOrder (x l b) k) :
      ‖(x i b).coeff k‖ ≤ 1 := by
    apply norm_le_one_of_bounded_moments (fun l => (x l b).coeff k) M _ i
    intro n
    let b' := (single (-k) 1 : O⸨X⸩) • b
    have he (l) : (x l (b'^n)).coeff 0 = (x l b).coeff k ^ n := by
      rw [map_pow, Sol.map_smul, ιmono]
      let y := single (-k) 1 * x l b
      obtain ⟨u, hu⟩ := hasOrder_zero_iff.mp
        (show HasOrder y 0 from ((hasOrder_single ..).mul (hb l)).mono (by omega))
      have hy : (x l b).coeff k = y.coeff 0 := by simp [y, coeff_single_mul]
      change (y^n).coeff 0 = _
      rw [hy, ← hu, ← map_pow]
      rw [← Int.natCast_zero, coeff_coe_powerSeries, coeff_coe_powerSeries,
          PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
    simpa only [coeff_sum, he] using h (b'^n)
  intro m
  obtain ⟨k, hk⟩ := exists_forall_hasOrder (fun l => x l a)
  by_cases hm : m < k
  · rw [(hk i).coeff_eq_zero hm, norm_zero]; exact zero_le_one
  let b := (single (-k) 1 : O⸨X⸩) • a
  let j := (m-k).toNat
  obtain ⟨c, hc⟩ := raise x b j
  have hb (l) : x l b = single (-k) 1 * x l a := by
    rw [Sol.map_smul, ιmono]
  have hh (l) : HasOrder (x l c) j := by
    rw [hc, hb]
    exact order_taylor (((hasOrder_single ..).mul (hk l)).mono (by omega)) _
  have := clead c j hh
  rwa [hc, coeff_taylor, Nat.choose_self, Nat.cast_one, one_mul, hb, coeff_single_mul, one_mul,
    show (j : ℤ) - -k = m by omega] at this

end Tame

open TensorProduct

/-- Integral branches from bounded sums. -/
lemma integral_branches {R : Type} [CommRing R] [Algebra R A] [Algebra.Etale R A]
    (f : R →+* (Integers p)⸨X⸩)
    (x : I → Sol ((includeLS p).comp f) A)
    (M : ℝ) (h : ∀ a : A, GaussLE (∑ i, x i a) M) (i : I) :
    ∃ y : Sol f A, ∀ a, includeLS p (y a) = x i a := by
  let := f.toAlgebra
  let e (l : I) : Sol (includeLS p) ((Integers p)⸨X⸩ ⊗[R] A) :=
    Sol.extendTensor (x l)
  have et (l : I) (c : (Integers p)⸨X⸩) (a : A) :
      e l (c ⊗ₜ[R] a) = includeLS p c * x l a :=
    Sol.extendTensor_tmul _ _ _
  have hh (a) : GaussLE (∑ l, e l a) M := by
    induction a using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp_rw [map_add, Finset.sum_add_distrib]; exact h₁.add h₂
    | tmul c a =>
      simp_rw [et, ← Finset.mul_sum]
      simpa only [one_mul] using (gaussLE_includeLS c).mul (h a)
  choose y hy using (show ∀ a, ∃ y, includeLS p y = x i a from fun a => by
    have h₁ := Tame.integral e M (fun b => hh b 0) i (1 ⊗ₜ[R] a)
    rw [et, map_one, one_mul] at h₁
    exact exists_includeLS _ h₁)
  let Y : A →+* (Integers p)⸨X⸩ :=
    { toFun := y
      map_one' := includeLS_injective (by rw [hy, map_one, map_one])
      map_zero' := includeLS_injective (by rw [hy, map_zero, map_zero])
      map_add' := fun a b => includeLS_injective (by rw [hy, map_add, map_add, hy, hy])
      map_mul' := fun a b => includeLS_injective (by rw [hy, map_mul, map_mul, hy, hy]) }
  refine ⟨⟨Y, fun r => includeLS_injective ?_⟩, hy⟩
  exact (hy _).trans ((x i).commutes _)

/-! ## A tilt estimate for integral branches

For use at each non-cuspidal finite puncture: in an integral branch over
t=c+z^e we vary t to c+z^e(1+T). By étaleness this lifts uniquely. Even
if e isn't invertible, the pole bound does not change: check over K,
where one can do the same by a formal rescaling.
-/

namespace Tilt

open PowerSeries (binomialSeries)

lemma root_unit (K : Type*) [CommRing K] [Algebra ℚ K] (e : ℕ) (he : 0 < e) :
    ∃ u : K⟦X⟧ˣ, PowerSeries.constantCoeff u.val = 1 ∧
      u.val ^ e = 1 + PowerSeries.X := by
  have hp (a : ℚ) (n : ℕ) :
      binomialSeries K a ^ n = binomialSeries K (a * n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, ← PowerSeries.binomialSeries_add, Nat.cast_succ,
                          mul_add, mul_one]
  have h : IsUnit (binomialSeries K (e : ℚ)⁻¹) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.binomialSeries_constantCoeff]
    exact isUnit_one
  refine ⟨h.unit, PowerSeries.binomialSeries_constantCoeff _, ?_⟩
  rw [IsUnit.unit_spec, hp, inv_mul_cancel₀ (by positivity)]
  simpa using (PowerSeries.binomialSeries_nat (A := K) (R := ℚ) 1)

section

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Evaluate a series in a nilpotent. -/
lemma eval_nil (f : R →+* S) (u : S) (hu : IsNilpotent u) :
    ∃ g : R⟦X⟧ →+* S, (∀ r, g (PowerSeries.C r) = f r) ∧ g PowerSeries.X = u := by
  have h : PowerSeries.HasSubst (PowerSeries.C u) := by
    change IsNilpotent (PowerSeries.constantCoeff _)
    rwa [PowerSeries.constantCoeff_C]
  let k := PowerSeries.substAlgHom (R := S) h
  refine ⟨PowerSeries.constantCoeff.comp (k.toRingHom.comp (PowerSeries.map f)), ?_, ?_⟩
  · intro r
    change PowerSeries.constantCoeff (k (PowerSeries.map f _)) = _
    rw [PowerSeries.map_C]
    exact (congrArg PowerSeries.constantCoeff (k.commutes (f r))).trans
      (PowerSeries.constantCoeff_C _)
  · change PowerSeries.constantCoeff (k (PowerSeries.map f PowerSeries.X)) = _
    rw [PowerSeries.map_X, PowerSeries.substAlgHom_X, PowerSeries.constantCoeff_C]

lemma eval_sum (g : R⟦X⟧ →+* S) (n : ℕ) (h : g PowerSeries.X ^ n = 0)
    (u : R⟦X⟧) :
    g u = ∑ i ∈ Finset.range n,
      g (PowerSeries.C (PowerSeries.coeff i u)) * g PowerSeries.X ^ i := by
  conv => lhs; rw [PowerSeries.eq_X_pow_mul_shift_add_trunc n u]
  rw [map_add, map_mul, map_pow, h, zero_mul, zero_add]
  rw [PowerSeries.trunc_apply, Nat.Ico_zero_eq_range]
  change g (Polynomial.coeToPowerSeries.ringHom
    (∑ i ∈ Finset.range n, Polynomial.monomial i (PowerSeries.coeff i u))) = _
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change g (Polynomial.monomial i (PowerSeries.coeff i u)) = _
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X, map_mul, map_pow]

end

end Tilt

open L

/-- Subrings of ℚ have at most one map to any commutative ring. -/
lemma subring_rat_unique {O : Subring ℚ} {R : Type*} [CommRing R] (f g : O →+* R) :
    f = g := by
  apply RingHom.ext
  intro x
  let q := x.val
  have h : (q.den : O) * x = q.num := Subtype.ext (by simp [q])
  have u : IsUnit (q.den : O) := by
    have hc : IsCoprime (q.num : O) (q.den : O) := by
      simpa using q.isCoprime_num_den.map (Int.castRingHom O)
    exact hc.isUnit_of_dvd' ⟨x, h.symm⟩ dvd_rfl
  apply (u.map f).mul_right_inj.mp
  rw [← map_mul, h, map_intCast, ← map_intCast g, ← h, map_mul, map_natCast, map_natCast]

/-- Core model coordinate homs are determined by t. -/
lemma coord_ext {B : Base} {O : Subring ℚ} {R : Type*} [CommRing R]
    {f g : B.Coord O →+* R} (h : f (B.t O) = g (B.t O)) : f = g :=
  B.coord_ext (DFunLike.congr_fun
    (subring_rat_unique (f.comp (algebraMap O _)) (g.comp (algebraMap O _)))) h

/-- Element of a model lifting the line variable. -/
def var (B : Base) (O : Subring ℚ) (A : Type*) [CommRing A] [Algebra (B.Coord O) A] : A :=
  algebraMap (B.Coord O) A (B.t O)

lemma ordinary_var (B : Base) (O : Subring ℚ) (A : Type*) [CommRing A] [Algebra (B.Coord O) A] :
    B.Ordinary (var B O A) :=
  (B.ordinary_t _).map (algebraMap _ _)

lemma over_of_var {B : Base} {O : Subring ℚ} [Algebra (B.Coord O) A]
    {R : Type*} [CommRing R] (f : A →+* R) (g : B.Coord O →+* R)
    (h : f (var B O A) = g (B.t O)) (r : B.Coord O) :
    f (algebraMap _ _ r) = g r :=
  DFunLike.congr_fun (coord_ext (f := f.comp (algebraMap _ _)) h) r

namespace Tilt
open LogHasse Curves

variable (B : Base) (O : Subring ℚ)
    [Algebra (B.Coord O) A] [Algebra.Etale (B.Coord O) A]

local notation "K" => ℂ_[p]
local notation "V" => Integers p

lemma lift_series {R : Type} [CommRing R] (f : A →+* R) (t : R⟦X⟧)
    (ht : PowerSeries.constantCoeff t = f (var B O A)) :
    ∃ g : A →+* R⟦X⟧, g (var B O A) = t ∧
      ∀ a, PowerSeries.constantCoeff (g a) = f a := by
  have ho : B.Ordinary t := by
    rw [B.ordinary_iff_dval, PowerSeries.isUnit_iff_constantCoeff, B.map_dval, ht]
    exact (ordinary_var ..).map f
  let base := B.eval
    (PowerSeries.C.comp ((f.comp (algebraMap (B.Coord O) A)).comp (algebraMap O _)))
    t ho
  have he : PowerSeries.constantCoeff.comp base =
      f.comp (algebraMap (B.Coord O) A) := by
    apply coord_ext
    rw [RingHom.comp_apply, B.eval_t, ht]
    rfl
  obtain ⟨g, hg, h⟩ := Taylor.exists_lift base f (DFunLike.congr_fun he)
  exact ⟨g, (hg (B.t O)).trans (B.eval_t ..), h⟩

/-- Formal variation of the branch. -/
lemma shift (f : A →+* V⸨X⸩) (c : V) (e : ℕ) (he : 0 < e)
    (hf : f (var B O A) = C c + single (e : ℤ) 1) :
    ∃ g : A →+* (V⸨X⸩)⟦X⟧,
      g (var B O A) = PowerSeries.C (C c) +
        (1 + PowerSeries.X) * PowerSeries.C (single (e : ℤ) 1) ∧
      (∀ a, PowerSeries.constantCoeff (g a) = f a) ∧
      (∀ a j, HasOrder (PowerSeries.coeff j (g a)) (f a).order) := by
  obtain ⟨g, hg, hg0⟩ := lift_series B O f
    (PowerSeries.C (C c) + (1 + PowerSeries.X) * PowerSeries.C (single (e : ℤ) 1))
    (by simp [hf])
  refine ⟨g, hg, hg0, ?_⟩
  obtain ⟨u, hu, hp⟩ := root_unit K e he
  have hvar : PowerSeries.map (includeLS p) (g (var B O A)) =
      scale u (includeLS p (f (var B O A))) := by
    rw [hg, hf, map_add, PowerSeries.map_C, map_mul, map_add, map_one, PowerSeries.map_X,
        PowerSeries.map_C]
    simp only [includeLS, map_add, mapHom_C, mapHom_single, map_one, scale_C, scale_single,
      zpow_natCast, Units.val_pow_eq_pow_val, hp, PowerSeries.map_X]
  have heq : (PowerSeries.map (includeLS p)).comp g =
      (scale u).comp ((includeLS p).comp f) :=
    Taylor.ext (B.Coord O)
      (over_of_var _ (((scale u).comp ((includeLS p).comp f)).comp
        (algebraMap (B.Coord O) A)) hvar)
      (fun a => by simp only [RingHom.comp_apply, constant_map, hg0, constant_scale hu])
  intro a j
  have ha : includeLS p (PowerSeries.coeff j (g a)) =
      PowerSeries.coeff j (scale u (includeLS p (f a))) := by
    rw [← PowerSeries.coeff_map]
    exact congrArg (PowerSeries.coeff j) (DFunLike.congr_fun heq a)
  rw [← hasOrder_mapHom_iff (f := algebraMap V K) Subtype.val_injective,
      ← includeLS, ha]
  exact order_scale u ((hasOrder_order _).mapHom _) _

/-- Recentring an integral branch. -/
lemma perturb (f : A →+* V⸨X⸩) (c : V) (e : ℕ) (he : 0 < e)
    (hf : f (var B O A) = C c + single (e : ℤ) 1)
    (t : V⸨X⸩) (ht : (p : V⸨X⸩) ∣ t - f (var B O A))
    (ho : HasOrder (t - f (var B O A)) 0) (n : ℕ) :
    ∃ y : A →+* (Red p n)⸨X⸩, y (var B O A) = reduceLS p n t ∧
      (∀ a, (p : (Red p n)⸨X⸩) ∣ y a - reduceLS p n (f a)) ∧
      ∀ a, HasOrder (y a) ((f a).order - n * e) := by
  obtain ⟨g, hg, h0, ho'⟩ := shift B O f c e he hf
  let w := (t - f (var B O A)) * single (-(e : ℤ)) 1
  have hw : (p : (Red p n)⸨X⸩) ∣ reduceLS p n w := by
    rw [← map_natCast (reduceLS p n)]
    exact map_dvd _ (dvd_mul_of_dvd_left ht _)
  have hn : reduceLS p n w ^ n = 0 :=
    zero_dvd_iff.mp
      ((ModPower.nil_of_hom (algebraMap (Red p n) (Red p n)⸨X⸩)) ▸ pow_dvd_pow_of_dvd hw n)
  obtain ⟨l, hl, hx⟩ := eval_nil (reduceLS p n) (reduceLS p n w) ⟨n, hn⟩
  refine ⟨l.comp g, ?_, ?_, ?_⟩
  · rw [RingHom.comp_apply, hg, map_add, hl, map_mul, map_add, map_one, hx, hl,
        ← map_one (reduceLS p n), ← map_add, ← map_mul, ← map_add]
    unfold w
    rw [add_mul, one_mul, ← add_assoc, ← hf, mul_assoc, single_mul_single,
        neg_add_cancel, mul_one, show (single 0 1 : V⸨X⸩) = 1 by rfl, mul_one, add_sub_cancel]
  · intro a
    have hd : PowerSeries.X ∣ g a - PowerSeries.C (f a) := by
      rw [PowerSeries.X_dvd_iff, map_sub, h0, PowerSeries.constantCoeff_C, sub_self]
    have := map_dvd l hd
    rw [map_sub, hl, hx] at this
    exact hw.trans this
  · intro a
    rw [RingHom.comp_apply, eval_sum l n (by rwa [hx])]
    refine hasOrder_sum fun i hi => ?_
    rw [hl, hx]
    have hwo : HasOrder (reduceLS p n w) (-e) :=
      (((ho.mul (hasOrder_single ..)).mono (by omega))).mapHom _
    apply (((ho' a i).mapHom _).mul (hwo.pow i)).mono
    rw [mul_neg, ← sub_eq_add_neg]
    gcongr
    exact (Finset.mem_range.mp hi).le

end Tilt
end OAI.NumberTheory.Transcendence.MumfordTate.F
