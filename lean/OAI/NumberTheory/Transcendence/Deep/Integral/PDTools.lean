module

public import Mathlib.RingTheory.DividedPowers.Basic
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Ainf

/-!
# Divided-power algebra for period evaluations

* The finite PD logarithm and its identities.
* pⁿ-power lifts.
* Lifting Witt vectors across arbitrary PD thickenings in finite characteristic;
  for the initiality argument constructing our coefficient sheaves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open Finset

variable {R S : Type*} [CommRing R] [CommRing S]
variable {I : Ideal R} {J : Ideal S}

/-! ## Logarithm -/

/-- PD logarithm of 1+x, summed through γ_L x. -/
def pmLog (d : DividedPowers I) (L : ℕ) (x : R) : R :=
  ∑ i ∈ range L, (-1)^i * ↑i.factorial * d (i+1) x

lemma map_pmLog (f : R →+* S) (d : DividedPowers I) (e : DividedPowers J)
    (L : ℕ) (x : R) (h : ∀ n, f (d n x) = e n (f x)) :
    f (pmLog d L x) = pmLog e L (f x) := by
  simp [pmLog, h]

lemma pmLog_zero (d : DividedPowers I) (L : ℕ) : pmLog d L 0 = 0 := by
  simp [pmLog, d.dpow_eval_zero]

lemma pmLog_mem (d : DividedPowers I) (L : ℕ) {x : R} (hx : x ∈ I) :
    pmLog d L x ∈ I := I.sum_mem fun i _ => I.mul_mem_left _ (d.dpow_mem (by simp) hx)

private lemma binomial_sum_inv (x : R) (L : ℕ) (hx : x^(L+1) = 0) (j : ℕ) :
    (1-x)^(j+1) * (∑ i ∈ range (L+1), x^i * ↑((i+j).choose i)) = 1 := by
  induction j with
  | zero =>
    simpa [hx] using (mul_neg_geom_sum x (L+1))
  | succ j ih =>
    rw [pow_succ, mul_assoc]
    refine Eq.trans ?_ ih
    congr 1
    rw [sub_mul, one_mul]
    conv_lhs => rhs; rw [sum_range_succ, mul_add, ← mul_assoc, ← pow_succ', hx]
    rw [zero_mul, add_zero, sum_range_succ' _ L, sum_range_succ' _ L,
      add_sub_right_comm, mul_sum, ← sum_sub_distrib]
    simp only [Nat.choose_zero_right]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [show i + 1 + (j + 1) = (i + 1 + j).succ by omega, Nat.choose_succ_succ,
      show i + 1 + j = i + (j + 1) by omega, Nat.cast_add, pow_succ']
    ring

private lemma sum_triangle_rectangle (f : ℕ → ℕ → R) (N : ℕ)
    (h : ∀ i j, N ≤ i ∨ N ≤ j → f i j = 0) :
    (∑ m ∈ range (N+N), ∑ i ∈ range (m+1), f i (m-i)) =
     ∑ i ∈ range N, ∑ j ∈ range N, f i j := by
  rw [sum_range_diag_flip]
  calc
    _ = ∑ i ∈ range N, ∑ j ∈ range (N+N-i), f i j := by
      symm
      exact sum_subset (range_mono (by omega)) fun i _ hi =>
        sum_eq_zero fun j _ => h _ _ (.inl (by simpa using hi))
    _ = _ := sum_congr rfl fun i hi => by
      rw [mem_range] at hi
      symm
      exact sum_subset (range_mono (by omega)) fun j _ hj =>
        h _ _ (.inr (by simpa using hj))

lemma pmLog_resize (d : DividedPowers I) {L K : ℕ} (h : L ≤ K) (x : R)
    (hx : ∀ n, L < n → d n x = 0) :
    pmLog d L x = pmLog d K x := by
  refine sum_subset (range_mono h) fun i _ hi => ?_
  have : L ≤ i := by simpa using hi
  rw [hx _ (by omega), mul_zero]

private lemma pmLog_sub (d : DividedPowers I) (L : ℕ) {x y : R}
    (hx : x ∈ I) (hy : y ∈ I)
    (h : ∀ n, L < n → ∀ z ∈ I, d n z = 0) :
    pmLog d L (y+x) - pmLog d L x =
    ∑ j ∈ range (L+1), ∑ i ∈ range (L+1),
      (-1)^(j+i) * ↑(j+i).factorial * (d (j+1) y * d i x) := by
  have lh : L ≤ L+1+(L+1) := by omega
  rw [pmLog_resize d lh (y+x) (fun n hn => h n hn _ (I.add_mem hy hx)),
    pmLog_resize d lh x (fun n hn => h n hn _ hx)]
  unfold pmLog
  rw [← sum_sub_distrib]
  refine Eq.trans ?_ (sum_triangle_rectangle (fun j i =>
    (-1)^(j+i) * ↑(j+i).factorial * (d (j+1) y * d i x)) _ ?_)
  · apply sum_congr rfl
    intro m _
    rw [d.dpow_add' hy hx, sum_range_succ', d.dpow_zero hy, one_mul, Nat.sub_zero,
      mul_add, add_sub_cancel_right, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [show m + 1 - (j+1) = m-j by omega, show j+(m-j) = m by omega]
  · rintro j i (hj|hi)
    · rw [h (j+1) (by omega) y hy, zero_mul, mul_zero]
    · rw [h i hi x hx, mul_zero, mul_zero]

/-- PD logarithm multiplication formula: assume all divided powers
above degree L vanish. The proof expands γ on x+(1+x)y, compares
coefficients of γ_{j+1} y by the negative-binomial identity (nilpotent
series); no division by integers. -/
lemma pmLog_mul (d : DividedPowers I) (L : ℕ) {x y : R}
    (hx : x ∈ I) (hy : y ∈ I)
    (h : ∀ n, L < n → ∀ z ∈ I, d n z = 0) :
    pmLog d L ((1+x)*(1+y)-1) = pmLog d L x + pmLog d L y := by
  rw [show (1+x)*(1+y)-1 = (1+x)*y+x by ring, ← sub_eq_iff_eq_add',
    pmLog_sub d L hx (I.mul_mem_left _ hy) h,
    pmLog_resize d (Nat.le_succ L) y (fun n hn => h n hn _ hy)]
  apply sum_congr rfl
  intro j _
  have hxpow : (-x)^(L+1) = 0 := by
    rw [neg_pow, ← d.factorial_mul_dpow_eq_pow hx, h _ (by omega) x hx, mul_zero, mul_zero]
  have hinv := binomial_sum_inv _ L hxpow j
  rw [sub_neg_eq_add] at hinv
  conv_rhs =>
    rw [← mul_one (_ * d _ y)]
    right
    rw [← hinv, mul_sum]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [d.dpow_mul hy, ← Nat.add_choose_mul_factorial_mul_factorial j i, Nat.cast_mul,
    Nat.cast_mul, pow_add, neg_pow x, ← d.factorial_mul_dpow_eq_pow (n := i) hx,
    add_comm i j]
  ring

/-- Differential identity in minimal form. If D is a derivation with
`D (γ_{n+1} x) = γ_n x * D x`, take `mult z = z/(1+x) * D x`. -/
lemma d_pmLog {T : Type*} [AddCommGroup T]
    (d : DividedPowers I) (L : ℕ) {x : R} (hx : x ∈ I)
    (h : d L x = 0)
    (D mult : R →+ T) (hD : ∀ i, D (d (i+1) x) = mult (d i x * (1+x))) :
    D (pmLog d L x) = mult 1 := by
  have hg : (∑ i ∈ range L, (-x)^i) * (1+x) = 1 := by
    rw [← sub_neg_eq_add, geom_sum_mul_neg, neg_pow, ← d.factorial_mul_dpow_eq_pow hx,
        h, mul_zero, mul_zero, sub_zero]
  rw [← hg, sum_mul, map_sum]
  unfold pmLog
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  have cast : (((-1)^i * (i.factorial : ℤ) : ℤ) : R) =
      (-1)^i * ↑i.factorial := by simp
  rw [neg_pow x, ← d.factorial_mul_dpow_eq_pow (n := i) hx, ← mul_assoc, mul_assoc _ _ (1+x),
    ← cast, ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul, map_zsmul, hD]

/-! ## Multiplicative descent -/
section

variable {A B C : Type*} [MulOneClass A] [MulOneClass B] [MulOneClass C]

lemma descMul_exists
    (q : A →* B) (hq : Function.Surjective q)
    (f : A →* C) (hf : ∀ x y, q x = q y → f x = f y) :
    ∃ g : B →* C, ∀ x, g (q x) = f x := by
  choose t ht using hq
  exact ⟨{
    toFun := fun b => f (t b)
    map_one' := (hf (t 1) 1 (by rw [ht, map_one])).trans (map_one f)
    map_mul' := fun b c =>
      (hf _ _ (by rw [map_mul, ht, ht, ht])).trans (map_mul f (t b) (t c))
  }, fun x => hf _ _ (ht _)⟩

/-- Descend along a surjective multiplicative map. -/
def descMul
    (q : A →* B) (hq : Function.Surjective q)
    (f : A →* C) (hf : ∀ x y, q x = q y → f x = f y) :
    B →* C :=
  (descMul_exists q hq f hf).choose

lemma descMul_apply
    (q : A →* B) (hq : Function.Surjective q)
    (f : A →* C) (hf : ∀ x y, q x = q y → f x = f y) (x : A) :
    descMul q hq f hf (q x) = f x :=
  (descMul_exists q hq f hf).choose_spec x

end

/-! ## Power congruences -/

variable {p : ℕ} [Fact p.Prime]

def redPow (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    R →+* Red p R where
  toFun x := Red.of p R (x^p)
  map_one' := by simp
  map_mul' := by intros; rw [mul_pow, map_mul]
  map_zero' := by simp [(Fact.out (p := p.Prime)).ne_zero]
  map_add' x y := by
    by_cases h : IsUnit (p : R)
    · exact (Red.sub h).allEq ..
    let : Fact (¬ IsUnit (p : R)) := ⟨h⟩
    rw [map_pow, map_add, add_pow_char, ← map_pow, ← map_pow]

lemma redPow_apply (x : R) : redPow p R x = Red.of p R (x^p) := rfl

lemma pd_redPow (d : DividedPowers I) : I ≤ RingHom.ker (redPow p R) := by
  intro x hx
  rw [RingHom.mem_ker, redPow_apply, Red.zero]
  rw [← d.factorial_mul_dpow_eq_pow hx]
  exact dvd_mul_of_dvd_left
    (Nat.cast_dvd_cast (Nat.dvd_factorial (Fact.out (p := p.Prime)).pos le_rfl)) _

lemma pd_pow (d : DividedPowers I) (n : ℕ) (hn : (p : R)^n = 0)
    {x y : R} (hxy : x - y ∈ I) :
    x^(p^n) = y^(p^n) := by
  have hz := pd_redPow (p := p) d hxy
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, redPow_apply, redPow_apply, Red.eql] at hz
  cases n with
  | zero =>
    rw [pow_zero] at hn
    exact (subsingleton_of_zero_eq_one hn.symm).allEq ..
  | succ k =>
    have hh := dvd_sub_pow_of_dvd_sub hz k
    rw [hn, zero_dvd_iff, sub_eq_zero] at hh
    rw [pow_succ', pow_mul, pow_mul, hh]

/-! ## Lifting Witt maps -/

variable {A : Type*} [CommRing A]

namespace Ainf

/-- Lifting prescribed first digit. -/
lemma exists_digit (f : Ainf p A →+* Red p R) (hw : Whole (p : R)) :
    ∃ g : Ainf p A →+* R, ∀ x, Red.of p R (g x) = f x := by
  have h : RingHom.ker red ≤ RingHom.ker f := by
    intro x hx
    rw [RingHom.mem_ker, red_zero] at hx
    obtain ⟨y,rfl⟩ := hx
    rw [RingHom.mem_ker, map_mul, map_natCast, Red.kill, zero_mul]
  refine ⟨lift (red.liftOfSurjective red_surj ⟨f, h⟩) hw, fun x => ?_⟩
  rw [mod_lift, RingHom.liftOfSurjective_comp_apply]

/-- Uniqueness across a divided-power thickening. -/
lemma ext_pd (d : DividedPowers I) (f g : Ainf p A →+* R) (hw : Whole (p : R))
    (h : ∀ x, f x - g x ∈ I) :
    f = g := by
  refine RingHom.ext (ext hw fun x => ?_)
  let y := teich (Tilt.shift 1 x)
  have hh := pd_redPow (p := p) d (h y)
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, redPow_apply, redPow_apply, ← map_pow f,
    ← map_pow g] at hh
  simpa [y, ← map_pow teich, Tilt.shift_one_pow] using hh

/-- Existence across a divided-power thickening. -/
lemma lift_pd (d : DividedPowers I)
    (π : R →+* S) (hs : Function.Surjective π) (hk : RingHom.ker π ≤ I)
    (f : Ainf p A →+* S) (hw : Whole (p : R)) (hw' : Whole (p : S)) :
    ∃ g : Ainf p A →+* R, ∀ x, π (g x) = f x := by
  let r : S →+* Red p R :=
    π.liftOfSurjective hs ⟨redPow p R, hk.trans (pd_redPow d)⟩
  have hr (x : S) : Red.map p π (r x) = Red.of p S (x ^ p) := by
    obtain ⟨y,rfl⟩ := hs x
    unfold r
    rw [RingHom.liftOfSurjective_comp_apply]
    change Red.map p π (redPow p R y) = _
    rw [redPow_apply, Red.map_of, map_pow]
  obtain ⟨g, hg⟩ := exists_digit ((r.comp f).comp φ.symm.toRingHom) hw
  refine ⟨g, ext (f := π.comp g) (g := f) hw' fun x => ?_⟩
  rw [RingHom.comp_apply, ← Red.map_of, hg, RingHom.comp_apply, RingHom.comp_apply, hr,
    ← map_pow]
  change Red.of p S (f ((φ.symm (teich x))^p)) = _
  rw [← map_pow, ← φ_teich, RingEquiv.symm_apply_apply]
end Ainf

end OAI.NumberTheory.Transcendence.Deep
