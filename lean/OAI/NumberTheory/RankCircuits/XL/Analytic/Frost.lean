module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Dew

/-!
# The action on residue at the Gauss place

* Frobenius congruence.
* Trivial action of inertia.
* How upper unipotents can also act trivially on residue.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

open HahnSeries
open Nat (Primes)

section Power
variable {k : Type*} [Field k]

/-- Power support for a strict ray. -/
lemma pow_support_ray (s : HahnSeries ℚ k) (r : ℚ) (d : ℚ)
    (h : ∀ i ∈ s.support, d*i < d*r) (n : ℕ) (hn : n ≠ 0) :
    ∀ i ∈ (s^n).support, d*i < d*(n*r) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases hz : n = 0
    · subst n; simpa using h
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    intro i hi
    obtain ⟨a,ha,b,hb,rfl⟩ := support_mul_subset hi
    rw [mul_add, mul_add]
    exact add_lt_add (ih hz _ ha) (h _ hb)

lemma pow_coeff_ray (s : HahnSeries ℚ k) (r : ℚ) (d : ℚ)
    (h : ∀ i ∈ s.support, d*i < d*r) (n : ℕ) (hn : n ≠ 0) :
    (s^n).coeff (n*r) = 0 :=
  by_contra fun h' => lt_irrefl _ (pow_support_ray s r d h n hn _ h')

lemma froben_coeff (q : Primes) [CharP k q.val] (s : HahnSeries ℚ k) (r : ℚ) :
    (s ^ q.val).coeff (q.val * r) = (s.coeff r)^q.val := by
  have : CharP (HahnSeries ℚ k) q.val := by
    rw [CharP.charP_iff_prime_eq_zero q.prop,
      ← map_natCast (algebraMap k (HahnSeries ℚ k)), CharP.cast_eq_zero, map_zero]
  let t := truncLT r s
  let u := single r (s.coeff r)
  let w := s - (t+u)
  have ht (i) (hi : i ∈ t.support) : 1*i < 1*r := by
    rw [one_mul, one_mul]
    unfold t at hi
    rw [support_truncLT] at hi
    exact hi.2
  have hw (i) (hi : i ∈ w.support) : -1*i < -1*r := by
    rw [neg_one_mul, neg_one_mul, neg_lt_neg_iff]
    by_contra! he
    apply hi
    unfold w t u
    rw [coeff_sub, coeff_add]
    rcases he.lt_or_eq with hl|rfl
    · rw [coeff_truncLT_of_lt hl, coeff_single_of_ne hl.ne, add_zero, sub_self]
    rw [coeff_truncLT_of_le le_rfl, coeff_single_same, zero_add, sub_self]
  have e : s ^ q.val = t ^ q.val + u ^ q.val + w ^ q.val := by
    rw [← add_pow_char, ← add_pow_char]
    congr 1
    exact (add_sub_cancel _ _).symm
  rw [e, coeff_add, coeff_add, pow_coeff_ray _ _ _ ht _ q.prop.ne_zero,
    pow_coeff_ray _ _ _ hw _ q.prop.ne_zero, add_zero, zero_add]
  rw [show u = single _ _ from rfl, single_pow, nsmul_eq_mul, coeff_single_same]

end Power

variable {v : AbsoluteValue ℂ ℝ} {q : Primes}

lemma froben_mod (hv : Reduces v q) (s : Series)
    (h : ∀ i, v (s.coeff i) ≤ 1) (r : ℚ) :
    v ((s.coeff r)^q.val - (s^q.val).coeff (q.val*r)) < 1 := by
  have := ice_char hv
  let f := algebraMap (ice hv) ℂ
  obtain ⟨t,rfl⟩ : ∃ t : HahnSeries ℚ (ice hv), mapH f t = s := by
    refine ⟨⟨fun i => ⟨_,h i⟩, ?_⟩, ?_⟩
    · exact s.isPWO_support'.mono fun _ hi he => hi (Subtype.ext he)
    · ext; rfl
  rw [← map_pow, coeff_mapH, coeff_mapH, ← map_pow]
  apply (ice_eq hv (t.coeff r ^ q.val) ((t^q.val).coeff (q.val*r))).mp
  rw [map_pow, ← coeff_mapH, ← coeff_mapH, map_pow, froben_coeff]

/-! ### Extending residue action from generators -/

variable [Weighted] {x : X}

/-- It suffices to know the desired congruence on a product and
one factor of magnitude one. -/
lemma residue_cancel (hv : IsNonarchimedean v)
    (f : X →+* X) (hf : ∀ y, gaussV v (f y) = gaussV v y) (n : ℕ)
    (hx : gaussV v x ≤ 1) {b} (hb : gaussV v b = 1)
    (hc : gaussV v (f b - b^n) < 1)
    (hd : gaussV v (f (x*b) - (x*b)^n) < 1) :
    gaussV v (f x - x^n) < 1 := by
  have hfb : gaussV v (f b) = 1 := (hf b).trans hb
  rw [← mul_one (gaussV v _), ← hfb, ← map_mul, hfb]
  have e : (f x - x^n) * f b =
      f (x*b) - (x*b)^n + -(x^n * (f b - b^n)) := by
    rw [map_mul, mul_pow]; ring
  rw [e]
  refine (gauss_nonarch hv _ _).trans_lt (max_lt hd ?_)
  rw [AbsoluteValue.map_neg, map_mul, map_pow]
  exact (mul_le_of_le_one_left ((gaussV v).nonneg _)
    (pow_le_one₀ ((gaussV v).nonneg _) hx)).trans_lt hc

lemma residue_on_light (hv : IsNonarchimedean v)
    (f : X →+* X) (hf : ∀ y, gaussV v (f y) = gaussV v y) (n : ℕ)
    (h : ∀ y, Light y → gaussV v y ≤ 1 → gaussV v (f y - y^n) < 1)
    (hx : gaussV v x ≤ 1) : gaussV v (f x - x^n) < 1 := by
  obtain ⟨b,hl,hb,hl'⟩ := light_unit_denom hv x
  exact residue_cancel hv f hf n hx hb (h _ hl hb.le)
    (h _ hl' (by rwa [map_mul, hb, mul_one]))

lemma residue_diag (hv : IsNonarchimedean v)
    (σ : Gal(ℂ/ℚ)) (he : ∀ c, v (σ c) = v c)
    (hs : ∀ c, v c ≤ 1 → v (σ c - c) < 1)
    (hx : gaussV v x ≤ 1) :
    gaussV v (diagAct σ x - x) < 1 := by
  conv_lhs => rhs; rhs; rw [← pow_one x]
  refine residue_on_light hv _ (gauss_diag hv hv σ he) 1 ?_ hx
  intro y hy hl
  rw [pow_one, ((hy.diagonal σ).sub hy).gauss_lt hv]
  intro r
  rw [map_sub, coeff_sub, diagAct_coeff]
  exact hs _ ((hy.gauss_le hv _).mp hl r)

lemma residue_frob (hv : Reduces v q)
    (σ : Gal(ℂ/ℚ)) (he : ∀ c, v (σ c) = v c)
    (hs : ∀ c, v c ≤ 1 → v (σ c - c^q.val) < 1)
    {g} (hg : Line g⁻¹ q.val 0)
    (hx : gaussV v x ≤ 1) :
    gaussV v (ratAct g (diagAct σ x) - x^q.val) < 1 := by
  have hd := gauss_diag hv.nonarch hv.nonarch σ he
  refine residue_on_light hv.nonarch ((ratAct g).comp (diagAct σ))
    (fun y => (gauss_line hv.nonarch hg _).trans (hd y)) _ ?_ hx
  intro y hy hl
  have l := ((hy.diagonal σ).rat g).sub (hy.pow q.val)
  rw [RingHom.comp_apply, l.gauss_lt hv.nonarch]
  intro i
  obtain ⟨r,rfl⟩ : ∃ r : ℚ, q.val * r = i := ⟨_, mul_div_cancel₀ i hg.pos.ne'⟩
  rw [map_sub, coeff_sub, hg.coeff_b0, diagAct_coeff, map_pow,
    ← sub_add_sub_cancel _ ((qxp y).coeff r ^ q.val)]
  have h := (hy.gauss_le hv.nonarch _).mp hl
  exact (hv.nonarch _ _).trans_lt
    (max_lt (hs _ (h r)) (froben_mod hv _ h r))

/-- An upper translation whose action returns after a q-power.

This light case is suitable for passage to the local group by rational
approximation; then use `residue_on_light`. -/
lemma residue_upper_light (hv : Reduces v q)
    {g b} (hg : Line g⁻¹ 1 b) (hl : Light x)
    {m : ℕ} (h : ratAct (g^(q.val ^ m)) x = x)
    (hx : gaussV v x ≤ 1) :
    gaussV v (ratAct g x - x) < 1 := by
  rw [((hl.rat g).sub hl).gauss_lt hv.nonarch]
  intro r
  let z := Complex.exp (2 * Real.pi * Complex.I * b * r)
  have step (y) : (qxp (ratAct g y)).coeff r = z * (qxp y).coeff r := by
    simpa only [one_mul] using hg.coeff y r
  have pow (n : ℕ) :
      (qxp (ratAct (g^n) x)).coeff r = z^n * (qxp x).coeff r := by
    induction n with
    | zero => rw [pow_zero, ratAct_one, pow_zero, one_mul]
    | succ n ih => rw [pow_succ',ratAct_mul,step,ih,pow_succ',mul_assoc]
  rw [map_sub, coeff_sub, step]
  by_cases hn : (qxp x).coeff r = 0
  · simp [hn]
  have hz : z^(q.val ^ m) = 1 :=
    mul_right_cancel₀ hn (by rw [← pow, h, one_mul])
  rw [← sub_one_mul, map_mul]
  exact (mul_le_of_le_one_right (v.nonneg _)
    ((hl.gauss_le hv.nonarch _).mp hx r)).trans_lt (ice_qroot hv hz)

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
