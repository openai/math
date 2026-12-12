module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient

public import Mathlib.Algebra.MvPolynomial.Monad
public import OAI.NumberTheory.Transcendence.CurvePeriods.Jets.SlabExact
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # A restricted operator for the jet estimate

The operator multiplies coefficients diagonally by a polynomial in one
exponent from each sample, then restricts to a product of hyperplanes.
A finite-difference identity shows the output only depends on low jets.
On the other hand one particular tail coefficient of the output is
an explicit short sum; later a slab detector leaves one dominant term.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Jets

open MvPolynomial fwdDiff
open scoped Classical

variable {n Λ K : Type} {m : ℕ}

/-- Selected lanes with y and z distinguished. -/
structure Slice (n Λ : Type) where
  lane : n ↪ Λ
  y : n
  z : n
  ne : y ≠ z

namespace Slice

variable (S : Slice n Λ)

local notation "Pol" => MvPolynomial (Λ × Fin m) K
local notation "Deg" => (Λ × Fin m →₀ ℕ)
local notation "Lattice" => (Fin m → ℤ)

section algebra
variable [Field K]

def tail (d : Deg) : Deg :=
  d.filter (fun s => s.1 ≠ S.lane S.z ∧ s.1 ≠ S.lane S.y)

def last (d : Deg) : Lattice :=
  fun i => d (S.lane S.z, i)

lemma eq_of_tail_last [Fintype n] {d e : Deg}
    (hsum : ∀ i, ∑ j : n, d (S.lane j, i) = ∑ j : n, e (S.lane j, i))
    (ht : S.tail d = S.tail e) (hz : S.last d = S.last e) :
    d = e := by
  ext ⟨l, i⟩
  have eq (a : Λ) (ha : a ≠ S.lane S.y) : d (a,i) = e (a,i) := by
    by_cases h : a = S.lane S.z
    · subst a
      simpa [last] using congrFun hz i
    · simpa [tail, Finsupp.filter_apply, h, ha] using DFunLike.congr_fun ht (a, i)
  by_cases h : l = S.lane S.y
  · subst l
    specialize hsum i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ S.y),
      ← Finset.sum_erase_add Finset.univ (fun j => e (S.lane j,i)) (Finset.mem_univ S.y)]
      at hsum
    rw [Finset.sum_congr rfl (fun j hj => eq (S.lane j)
      (S.lane.injective.ne (Finset.mem_erase.mp hj).1))] at hsum
    exact add_left_cancel hsum
  · exact eq _ h

/-! ## Diagonal operator -/

def diagFun (q : Lattice → ℤ) (p : Pol) : Pol :=
  ∑ d ∈ p.support, monomial d (coeff d p * (q (S.last d) : K))

lemma coeff_diagFun (q : Lattice → ℤ) (p : Pol) (d : Deg) :
    coeff d (S.diagFun q p) = coeff d p * (q (S.last d) : K) := by
  simp [diagFun, coeff_sum, coeff_monomial]
  exact Or.inl

def diag (q : Lattice → ℤ) : Pol →ₗ[K] Pol where
  toFun := S.diagFun q
  map_add' := by intros; ext; simp [coeff_diagFun, coeff_add_apply, add_mul]
  map_smul' := by intros; ext; simp [coeff_diagFun, mul_assoc]

lemma coeff_diag (q : Lattice → ℤ) (p : Pol) (d : Deg) :
    coeff d (S.diag q p) = coeff d p * (q (S.last d) : K) :=
  coeff_diagFun ..

lemma support_diag (q : Lattice → ℤ) (p : Pol) :
    (S.diag q p).support ⊆ p.support := by
  intro d hd
  rw [mem_support_iff] at hd
  change coeff d (S.diag q p) ≠ 0 at hd
  rw [coeff_diag] at hd
  exact mem_support_iff.mpr (left_ne_zero_of_mul hd)

lemma diag_X_mul (q : Lattice → ℤ) (p : Pol) (j : n) (i : Fin m) :
    S.diag q (X (S.lane j, i) * p) =
      X (S.lane j, i) * S.diag q p +
        (if j = S.z then X (S.lane j, i) * S.diag (Δ_[Pi.single i 1] q) p else 0) := by
  ext d
  change coeff d (S.diag q (X (S.lane j, i) * p)) =
    coeff d (X (S.lane j, i) * S.diag q p +
      (if j = S.z then X (S.lane j, i) * S.diag (Δ_[Pi.single i 1] q) p else 0))
  by_cases h : (S.lane j, i) ∈ d.support
  · obtain ⟨d, rfl⟩ : ∃ e : Deg, d = Finsupp.single (S.lane j, i) 1 + e :=
      exists_add_of_le (Finsupp.single_le_iff.mpr
        (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)))
    have hx (f : Pol) :
        coeff (Finsupp.single (S.lane j, i) 1 + d) (X (S.lane j, i) * f) = coeff d f :=
      coeff_X_mul d _ f
    rw [coeff_diag, hx, coeff_add_apply, hx, coeff_diag]
    by_cases hj : j = S.z
    · rw [ite_eq_left hj, hx, coeff_diag]
      have e : S.last (Finsupp.single (S.lane j, i) 1 + d) = S.last d + Pi.single i 1 := by
        ext k
        by_cases hk : i = k
        · simp [last, hj, hk, add_comm]
        · simp [last, Ne.symm hk]
      rw [e, fwdDiff, Int.cast_sub]
      ring
    · have e : S.last (Finsupp.single (S.lane j, i) 1 + d) = S.last d := by
        ext k
        simp [last, hj]
      rw [ite_eq_right hj, coeff_zero_apply, add_zero, e]
  · split <;> simp only [coeff_diag, coeff_X_mul_apply, h, ite_false, zero_mul,
      coeff_add_apply, add_zero]

variable [Fintype n]

/-- The linear form defining the hyperplane at sample i. -/
def form (i : Fin m) (a : n → K) : Pol :=
  ∑ j, a j • X (S.lane j, i)

lemma diag_form_mul (q : Lattice → ℤ) (p : Pol) (i : Fin m) (a : n → K) :
    S.diag q (S.form i a * p) =
      S.form i a * S.diag q p +
      a S.z • X (S.lane S.z, i) * S.diag (Δ_[Pi.single i 1] q) p := by
  simp [form, Finset.sum_mul, diag_X_mul, smul_add, smul_ite,
    Finset.sum_add_distrib]

/-! ## Restricting to tilted hyperplanes -/

def slope (a : n → K) : K := -(a S.y / a S.z)

def liftZ (i : Fin m) (a : n → K) : Pol :=
  ∑ j ∈ Finset.univ.erase S.z,
    (-(a j / a S.z)) • if j = S.y then 1 else X (S.lane j, i)

lemma liftZ_constantCoeff (i : Fin m) (a : n → K) :
    constantCoeff (S.liftZ i a) = S.slope a := by
  simp [liftZ, smul_eq_C_mul, slope, apply_ite constantCoeff, Ne.symm S.ne]

def subst (a : Fin m → n → K) (x : Λ × Fin m) : Pol :=
  if x.1 = S.lane S.z then S.liftZ x.2 (a x.2)
  else if x.1 = S.lane S.y then 1 else X x

def restrict (a : Fin m → n → K) : Pol →ₐ[K] Pol :=
  bind₁ (S.subst a)

lemma restrict_form (a : Fin m → n → K) (i : Fin m) (ha : a i S.z ≠ 0) :
    S.restrict a (S.form i (a i)) = 0 := by
  unfold restrict form
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ S.z)]
  simp only [map_add, map_sum, map_smul, bind₁_X_right, subst, S.lane.injective.eq_iff,
    ite_true, liftZ, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [ite_eq_right (Finset.mem_erase.mp hj).1, smul_smul, mul_neg, mul_div_cancel₀ _ ha, neg_smul,
    add_neg_cancel]

/-- Composite: diagonal, then restrict. -/
def op (a : Fin m → n → K) (q : Lattice → ℤ) : Pol →ₗ[K] Pol :=
  (S.restrict a).toLinearMap.comp (S.diag q)

lemma op_kills (a : Fin m → n → K) (q : Lattice → ℤ) (p : Pol)
    (i : Fin m) (ha : a i S.z ≠ 0)
    (d : ℕ) (hd : Δ_[Pi.single i 1]^[d] q = 0)
    (hp : S.form i (a i) ^ d ∣ p) :
    S.op a q p = 0 := by
  change S.restrict a (S.diag q p) = 0
  induction d generalizing q p with
  | zero =>
    change q = 0 at hd
    have eq : S.diag q p = 0 := by ext; simp [hd, coeff_diag]
    rw [eq, map_zero]
  | succ d ih =>
    obtain ⟨f, rfl⟩ := hp
    rw [pow_succ', mul_assoc, diag_form_mul, map_add, map_mul, restrict_form _ _ _ ha,
      zero_mul, zero_add, map_mul, ih _ _ hd (dvd_mul_right _ _), mul_zero]

variable [Fintype Λ]

lemma restrict_monomial (a : Fin m → n → K) (d : Deg) (c : K) :
    S.restrict a (monomial d c) =
      monomial (S.tail d) c * ∏ i, S.liftZ i (a i) ^ d (S.lane S.z, i) := by
  rw [restrict, bind₁_monomial, ← Finsupp.prod, Finsupp.prod_fintype _ _ (by simp),
    monomial_eq, Finsupp.prod_fintype _ _ (by simp), mul_assoc,
    Fintype.prod_prod_type_right, Fintype.prod_prod_type_right,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (S.lane S.z))]
  apply congrArg₂ (· * ·)
  · symm
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (S.lane S.z))]
    have hz : S.tail d (S.lane S.z, i) = 0 := by simp [tail]
    rw [hz, pow_zero, mul_one]
    refine Finset.prod_congr rfl fun l hl => ?_
    by_cases h : l = S.lane S.y <;>
      simp only [tail, Finsupp.filter_apply, Ne, (Finset.mem_erase.mp hl).1, subst] <;>
      simp [h]
  · simp [subst]

lemma coeff_op_minimal (a : Fin m → n → K) (q : Lattice → ℤ) (p : Pol) (t : Deg)
    (hmin : ∀ d ∈ p.support, S.tail d ≤ t → S.tail d = t) :
    coeff t (S.op a q p) =
      ∑ d ∈ p.support.filter (fun d => S.tail d = t),
        (coeff d p * (q (S.last d) : K)) * ∏ i, S.slope (a i) ^ d (S.lane S.z, i) := by
  change coeff t (S.restrict a (S.diagFun q p)) = _
  rw [diagFun, map_sum, coeff_sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [restrict_monomial]
  have coeffMul (s : Deg) (r : K) (f : Pol) :
      coeff t (monomial s r * f) = if s ≤ t then r * coeff (t - s) f else 0 :=
    coeff_monomial_mul' t s r f
  rw [coeffMul]
  by_cases h : S.tail d ≤ t
  · have hc (f : Pol) : constantCoeff f = coeff 0 f := constantCoeff_eq f
    rw [ite_eq_left h, ite_eq_left (hmin d hd h), hmin d hd h, tsub_self, ← hc, map_prod]
    simp_rw [map_pow, liftZ_constantCoeff]
  · rw [ite_eq_right h, ite_eq_right (ne_of_not_ge h).symm]

end algebra

/-! ## Large restricted coefficient -/

open Real (exp)

lemma last_sub_inBox {D : Fin m → ℝ} (hD : ∀ i, 0 < D i) {d e : Deg}
    (hd : Slab.level D (S.last d) ≤ 1) (he : Slab.level D (S.last e) ≤ 1) :
    Slab.InBox D 1 (S.last d - S.last e) := by
  have pos (b : Deg) (i) : (0 : ℝ) ≤ S.last b i := by simp [last]
  have le (b : Deg) (h : Slab.level D (S.last b) ≤ 1) (i) :
      (S.last b i : ℝ) ≤ 1 * D i := by
    rw [← div_le_iff₀ (hD i)]
    exact (Finset.single_le_sum (f := fun j => (S.last b j : ℝ) / D j)
      (fun j _ => div_nonneg (pos b j) (hD j).le) (Finset.mem_univ i)).trans h
  intro i
  rw [Int.norm_eq_abs, Pi.sub_apply, Int.cast_sub, abs_le]
  constructor <;> linarith only [le d hd i, le e he i, pos d i, pos e i]

variable [NormedField K]

lemma norm_intCast_le (z : ℤ) : ‖(z : K)‖ ≤ ‖z‖ := by
  simpa using norm_zsmul_le z (1 : K)

/-- Very simple Liouville input used for integer coefficients. -/
def IntegerBound (K : Type) [NormedField K] :=
  ∀ z : ℤ, z ≠ 0 → 1 ≤ ‖(z : K)‖ * ‖z‖

lemma IntegerBound.exp_le_norm (h : IntegerBound K) {z : ℤ} (hz : z ≠ 0)
    {A : ℝ} (hb : ‖z‖ ≤ exp A) : exp (-A) ≤ ‖(z : K)‖ := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  exact (h z hz).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

private lemma sum_large {ι : Type} (s : Finset ι) (f : ι → K) {x : ι} (hx : x ∈ s)
    {A L : ℝ} (hA : 1 ≤ A) (hcard : (s.card : ℝ) ≤ exp A)
    (hmain : exp (-2*A + L) ≤ ‖f x‖)
    (hoff : ∀ y ∈ s, y ≠ x → ‖f y‖ ≤ exp (-4*A + L)) :
    exp (-3*A + L) ≤ ‖∑ y ∈ s, f y‖ := by
  have hrest : ‖∑ y ∈ s.erase x, f y‖ ≤ exp (-3*A + L) := by
    refine (norm_sum_le_of_le _ (fun y hy =>
      hoff y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, show -3*A + L = A + (-4*A + L) by ring,
      Real.exp_add A]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card
      (Finset.erase_subset ..))).trans hcard) (by positivity)
  have hbig : 2 * exp (-3*A + L) ≤ ‖f x‖ := by
    refine le_trans ?_ hmain
    rw [show -2*A + L = A + (-3*A + L) by ring, Real.exp_add A]
    gcongr
    linarith only [hA, Real.add_one_le_exp A]
  have h := norm_sub_le (∑ y ∈ s, f y) (∑ y ∈ s.erase x, f y)
  have e := Finset.sum_erase_add s f hx
  rw [← e, add_sub_cancel_left] at h
  rw [e] at h
  linarith only [hrest, hbig, h]

lemma op_large [Fintype n] [Fintype Λ]
    (hint : IntegerBound K) {D : Fin m → ℝ} (hD : ∀ i, 0 < D i)
    {A L c δ : ℝ} (hA : 1 ≤ A) (hL : 0 ≤ L) (hsep : 6*A ≤ L*c)
    {r : Lattice → ℤ} (hr : Slab.Detects D c δ A r)
    (a : Fin m → n → K) (hslope : ∀ i, ‖S.slope (a i)‖ = exp (-L / D i))
    (p : Pol) (hne : p ≠ 0)
    (hsum : ∀ d ∈ p.support, ∀ e ∈ p.support,
      ∀ i, ∑ j, d (S.lane j, i) = ∑ j, e (S.lane j, i))
    (hlevel : ∀ d ∈ p.support, Slab.level D (S.last d) ≤ 1)
    (hcard : (p.support.card : ℝ) ≤ exp A)
    (hb : ∀ d, ∃ z : ℤ, coeff d p = z ∧ ‖z‖ ≤ exp A) :
    ∃ q : Lattice → ℤ, (∀ i, Slab.Degree q (Pi.single i 1) (δ * D i)) ∧
      (∀ d : Deg, Slab.level D (S.last d) ≤ 1 → ‖q (S.last d)‖ ≤ exp A) ∧
      ∃ t : Deg, exp (-3*A-L) ≤ ‖coeff t (S.op a q p)‖ := by
  -- A componentwise minimal tail. At this tail only exponents with
  -- exactly the same tail can contribute.
  obtain ⟨b, hbmem, hbt⟩ := p.support.exists_minimalFor S.tail
    (support_nonempty.mpr hne)
  let t := S.tail b
  let s := p.support.filter (fun d => S.tail d = t)
  let w (d : Deg) := Slab.level D (S.last d)
  obtain ⟨x, hx, hxmin⟩ := Finset.exists_min_image s w
    ⟨b, Finset.mem_filter.mpr ⟨hbmem, rfl⟩⟩
  obtain ⟨hxp, hxt⟩ := Finset.mem_filter.mp hx
  -- Center the detector at x; it kills terms of similar level.
  let q (z : Lattice) := r (z - S.last x)
  have hqb (d : Deg) (hd : w d ≤ 1) : ‖q (S.last d)‖ ≤ exp A :=
    hr.2.2.1 _ (S.last_sub_inBox hD hd (hlevel x hxp))
  refine ⟨q, fun i => (hr.2.1 i).shift (-S.last x), hqb, t, ?_⟩
  have wt (d : Deg) :
      ‖∏ i, S.slope (a i) ^ d (S.lane S.z, i)‖ = exp (-L * w d) := by
    simp only [norm_prod, norm_pow, hslope, ← Real.exp_nat_mul, ← Real.exp_sum]
    unfold w last Slab.level
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [S.coeff_op_minimal a q p t (fun _ hd h => h.antisymm (hbt hd h))]
  refine (le_trans ?_ (sum_large s _ hx hA ((Nat.cast_le.mpr
    (Finset.card_filter_le ..)).trans hcard) (L := -L * w x) ?_ ?_))
  · have h : w x ≤ 1 := hlevel x hxp
    rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left h hL]
  · -- Nonzero integer coefficients, giving the lower bound.
    obtain ⟨z, hz, hzb⟩ := hb x
    rw [norm_mul, wt, norm_mul, hz, Real.exp_add (-2*A), show -2*A = -A + -A by ring,
      Real.exp_add (-A)]
    have hz0 : z ≠ 0 := by
      intro e
      rw [e, Int.cast_zero] at hz
      exact mem_support_iff.mp hxp hz
    have hq0 : q (S.last x) ≠ 0 := by simpa [q] using hr.1
    gcongr
    · exact hint.exp_le_norm hz0 hzb
    · exact hint.exp_le_norm hq0 (hqb x (hlevel x hxp))
  · intro y hy hyx
    obtain ⟨hyp, hyt⟩ := Finset.mem_filter.mp hy
    have hylevel := hlevel y hyp
    by_cases hclose : w y - w x ≤ c
    · have hk : q (S.last y) = 0 := by
        apply hr.2.2.2
        · refine Slab.mem_slab.mpr ⟨S.last_sub_inBox hD hylevel (hlevel x hxp), ?_⟩
          rw [show Slab.level D (S.last y - S.last x) = w y - w x by
            simp [Slab.level, w, sub_div, Finset.sum_sub_distrib]]
          rwa [abs_of_nonneg (sub_nonneg.mpr (hxmin y hy)), one_mul]
        · exact fun h => hyx (S.eq_of_tail_last (hsum y hyp x hxp)
            (hyt.trans hxt.symm) (sub_eq_zero.mp h))
      rw [hk, Int.cast_zero, mul_zero, zero_mul, norm_zero]
      positivity
    · -- Terms beyond the thin slab are tiny because of the tilt.
      obtain ⟨z, hz, hzb⟩ := hb y
      rw [norm_mul, wt, norm_mul, hz]
      calc
        _ ≤ exp A * exp A * exp (-L * w y) := by
          gcongr
          · exact (norm_intCast_le z).trans hzb
          · exact (norm_intCast_le _).trans (hqb y hylevel)
        _ ≤ _ := by
          rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          linarith only [hsep, mul_le_mul_of_nonneg_left (lt_of_not_ge hclose).le hL]

open Real (log)

/-- Quantifiers for convenience. `w` are sample scales, `G` is the total
degree budget after weighting by those scales. `u` and `v` are the lower
and upper tilt rates. The output exponent does not deteriorate as the
number of samples grows or `δ` shrinks. This uniformity is important for
boosting. -/
theorem large_restriction (hint : IntegerBound K) (m : ℕ)
    {u v δ : ℝ} (hu : 0 < u) (hv : 0 < v) (hδ : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ B ≥ (1 : ℝ),
      ∀ (w : Fin m → ℝ) (G : ℝ), (∀ i, B ≤ w i) →
      (∀ i j, i < j → B * w i ≤ w j) → (∀ i, B * w i ≤ G) → B ≤ G →
      ∀ {n Λ : Type} [Fintype n] [Fintype Λ] (S : Slice n Λ) (a : Fin m → n → K),
      (∀ i, exp (-v * w i) ≤ ‖S.slope (a i)‖ ∧ ‖S.slope (a i)‖ ≤ exp (-u * w i)) →
      ∀ p : MvPolynomial (Λ × Fin m) K, p ≠ 0 →
      (∀ d ∈ p.support, ∀ e ∈ p.support,
        ∀ i, ∑ j, d (S.lane j, i) = ∑ j, e (S.lane j, i)) →
      (∀ d ∈ p.support, ∑ i, w i * d (S.lane S.z, i) ≤ G) →
      (p.support.card : ℝ) ≤ exp (b*G) →
      (∀ d, ∃ z : ℤ, coeff d p = z ∧ ‖z‖ ≤ exp (b*G)) →
      ∃ q : (Fin m → ℤ) → ℤ,
        (∀ i, Slab.Degree q (Pi.single i 1) (δ*G / w i)) ∧
        (∀ d : Λ × Fin m →₀ ℕ, ∑ i, w i * d (S.lane S.z, i) ≤ G →
          ‖q (S.last d)‖ ≤ exp (b*G)) ∧
        ∃ t, exp (-(3+v)*G) ≤ ‖coeff t (S.op a q p)‖ := by
  let ρ := min 1 (δ*u/v)
  have hρ : 0 < ρ := by positivity
  have hρ' : ρ*v ≤ δ*u := (le_div_iff₀ hv).mp (min_le_right ..)
  obtain ⟨c, hc, C, hC, R, hR, hdet⟩ := Slab.detector m hρ (min_le_left ..)
  let b := min 1 (v*c/6)
  have hb : 0 < b := by positivity
  have hb1 : b ≤ 1 := min_le_left ..
  have hb' : 6*b ≤ v*c := (le_div_iff₀' (by norm_num)).mp (min_le_right ..)
  let B := max (max R (R*v/u)) (max (1/b) (C*v/(b*u)))
  have BR : R ≤ B := le_max_of_le_left (le_max_left ..)
  have BR' : R*v ≤ B*u :=
    (div_le_iff₀ hu).mp (le_max_of_le_left (le_max_right ..))
  have Bb : 1/b ≤ B := le_max_of_le_right (le_max_left ..)
  have BC : C*v ≤ B * (b*u) :=
    (div_le_iff₀ (by positivity)).mp (le_max_of_le_right (le_max_right ..))
  have B1 := hR.trans BR
  refine ⟨b, hb, hb1, B, B1, ?_⟩
  intro w G hw hr hgw hg n Λ _ _ S a hs p hp hsum hd hcard hcoeff
  have wp (i) : 0 < w i := zero_lt_one.trans_le (B1.trans (hw i))
  have gp : 0 < G := zero_lt_one.trans_le (B1.trans hg)
  have hA : 1 ≤ b*G := (div_le_iff₀' hb).mp (Bb.trans hg)
  let s (i : Fin m) := -log ‖S.slope (a i)‖
  have es (i) : ‖S.slope (a i)‖ = exp (- s i) := by
    rw [show - s i = log ‖S.slope (a i)‖ from neg_neg _,
      Real.exp_log ((Real.exp_pos _).trans_le (hs i).1)]
  have slo (i) : u*w i ≤ s i := by
    have := (hs i).2
    rwa [es i, Real.exp_le_exp, neg_mul, neg_le_neg_iff] at this
  have shi (i) : s i ≤ v*w i := by
    have := (hs i).1
    rwa [es i, Real.exp_le_exp, neg_mul, neg_le_neg_iff] at this
  have sp (i) : 0 < s i := (mul_pos hu (wp i)).trans_le (slo i)
  let L := v*G
  have hL : 0 < L := by positivity
  let D (i : Fin m) := L / s i
  have hD (i) : R ≤ D i := by
    rw [show D i = L/s i from rfl, le_div_iff₀ (sp i)]
    calc
      _ ≤ B * (v*w i) := by
        have := sp i
        gcongr
        exact shi i
      _ = v * (B*w i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hgw i) hv.le
  have dp (i) : 0 < D i := div_pos hL (sp i)
  have hDr (i j) (hij : i < j) : R * D j ≤ D i := by
    unfold D
    rw [← mul_div_assoc, div_le_div_iff₀ (sp j) (sp i),
      mul_comm R L, mul_assoc, mul_le_mul_iff_right₀ hL]
    calc
      _ ≤ R * (v*w i) := mul_le_mul_of_nonneg_left (shi i) (by positivity)
      _ ≤ u * (B*w i) := by
        linarith only [mul_le_mul_of_nonneg_right BR' (wp i).le]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hr i j hij) hu.le).trans (slo j)
  have hDT (i) : D i ≤ (b*G)/C := by
    rw [show D i = v*G / s i from rfl, div_le_div_iff₀ (sp i) hC]
    have : u*B ≤ s i := (mul_le_mul_of_nonneg_left (hw i) hu.le).trans (slo i)
    linarith only [mul_le_mul_of_nonneg_right BC gp.le,
      mul_le_mul_of_nonneg_left this (mul_pos hb gp).le]
  obtain ⟨r, hr⟩ := hdet D _ (by positivity) hD hDr hDT
  rw [mul_div_cancel₀ _ hC.ne'] at hr
  have hlev (d : Λ × Fin m →₀ ℕ)
      (h : ∑ i, w i * d (S.lane S.z, i) ≤ G) :
      Slab.level D (S.last d) ≤ 1 := by
    rw [← mul_le_mul_iff_right₀ hL, mul_one, Slab.level, Finset.mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h hv.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [last, Int.cast_natCast, D]
    rw [div_div_eq_mul_div, mul_div_cancel₀ _ hL.ne', ← mul_assoc,
      mul_comm _ (s i)]
    exact mul_le_mul_of_nonneg_right (shi i) (by positivity)
  have sep : 6 * (b*G) ≤ L*c := by
    unfold L
    linarith only [mul_le_mul_of_nonneg_right hb' gp.le]
  have slope (i) : ‖S.slope (a i)‖ = exp (-L / D i) := by
    unfold D
    rw [neg_div, div_div_cancel₀ hL.ne', ← es]
  obtain ⟨q, hqd, hqb, t, ht⟩ := S.op_large hint dp hA hL.le sep hr a slope p hp hsum
    (fun d hd' => hlev d (hd d hd')) hcard hcoeff
  refine ⟨q, fun i => (hqd i).mono ?_, fun d h => hqb d (hlev d h), t,
    le_trans (Real.exp_le_exp.mpr ?_) ht⟩
  · unfold D L
    rw [← mul_div_assoc, div_le_div_iff₀ (sp i) (wp i)]
    linarith only [mul_le_mul_of_nonneg_right hρ' (mul_pos gp (wp i)).le,
      mul_le_mul_of_nonneg_left (slo i) (mul_pos hδ gp).le]
  · unfold L
    linarith only [mul_le_mul_of_nonneg_right hb1 gp.le]

end Slice

end OAI.NumberTheory.Transcendence.CurvePeriods.Jets
