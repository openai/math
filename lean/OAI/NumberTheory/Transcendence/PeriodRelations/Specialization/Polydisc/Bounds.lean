module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support
public import OAI.NumberTheory.Transcendence.Shared.LinearNormalization
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import OAI.NumberTheory.Transcendence.Arith.Scl
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.RootGrid
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Bounds on polynomials on polydiscs, in bits

Part of the high-index specialization proof (LW).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc

scoped notation "bit(" x ")" => (2:ℝ) ^ (x : ℝ)

lemma bit_mono {a b : ℝ} (h : a ≤ b) : bit(a) ≤ bit(b) :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

lemma up {x a b : ℝ} (h : x ≤ bit(a)) (hab : a ≤ b) : x ≤ bit(b) := h.trans (bit_mono hab)

lemma bit_pos (a : ℝ) : 0 < bit(a) := by positivity

lemma bit_add (a b : ℝ) : bit(a + b) = bit(a) * bit(b) := Real.rpow_add (by norm_num) _ _

lemma bit_pow (a : ℝ) (n : ℕ) : bit(a) ^ n = bit(a * n) := (Real.rpow_mul_natCast (by norm_num) _ _).symm

lemma le_bit_iff {a b : ℝ} : bit(a) ≤ bit(b) ↔ a ≤ b :=
  Real.rpow_le_rpow_left_iff (by norm_num)

variable {I : Type*}

lemma bit_sum (s : Finset I) (b : I → ℝ) : bit(∑ i ∈ s, b i) = ∏ i ∈ s, bit(b i) :=
  Real.rpow_sum_of_pos (by norm_num) _ _

section
variable {A : Type*} [NormedField A] {a b : ℝ} {x y : A}

lemma bitmul (h : ‖x‖ ≤ bit(a)) (k : ‖y‖ ≤ bit(b)) : ‖x * y‖ ≤ bit(a+b) := by
  rw [norm_mul, bit_add]
  exact mul_le_mul h k (norm_nonneg _) (bit_pos _).le

lemma bitpow (n : ℕ) (h : ‖x‖ ≤ bit(a)) : ‖x ^ n‖ ≤ bit(a*n) := by
  rw [norm_pow, ← bit_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h _

lemma bitprod {s : Finset I} {c : I → ℝ} {f : I → A}
    (h : ∀ i ∈ s, ‖f i‖ ≤ bit(c i)) :
    ‖∏ i ∈ s, f i‖ ≤ bit(∑ i ∈ s, c i) := by
  rw [norm_prod, bit_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) h

lemma bitprod_const {s : Finset I} {f : I → A} (h : ∀ i ∈ s, ‖f i‖ ≤ bit(a)) :
    ‖∏ i ∈ s, f i‖ ≤ bit(s.card * a) := by
  simpa using bitprod (c := fun _ => a) h

lemma bitadd (h : ‖x‖ ≤ bit(a)) (k : ‖y‖ ≤ bit(a)) : ‖x + y‖ ≤ bit(a+1) := by
  refine ((norm_add_le ..).trans (add_le_add h k)).trans ?_
  rw [bit_add, Real.rpow_one, mul_two]

lemma bitsub (h : ‖x‖ ≤ bit(a)) (k : ‖y‖ ≤ bit(a)) : ‖x - y‖ ≤ bit(a+1) :=
  by rw [sub_eq_add_neg]; exact bitadd h (by simpa using k)

lemma bitsum {s : Finset I} {f : I → A} (size : (s.card : ℝ) ≤ bit(b))
    (h : ∀ i ∈ s, ‖f i‖ ≤ bit(a)) :
    ‖∑ i ∈ s, f i‖ ≤ bit(b+a) := by
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, bit_add]
  exact mul_le_mul_of_nonneg_right size (bit_pos _).le

end

lemma card_d (n : ℕ) : (n+1 : ℝ) ≤ bit(n) := by
  rw [Real.rpow_natCast]
  exact_mod_cast Nat.lt_two_pow_self

namespace Uni

open Polynomial

variable {p : Polynomial ℂ} {r A : ℝ}

def Bound (p : Polynomial ℂ) (r A : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ bit(r) → ‖p.eval z‖ ≤ bit(A)

lemma Bound.coeff (h : Bound p r A) (i : ℕ) : ‖p.coeff i‖ ≤ bit(A - r*i) := by
  let c : ℂ := (bit(r) : ℝ)
  have nc : ‖c‖ = bit(r) := Complex.norm_of_nonneg (bit_pos _).le
  obtain ⟨z, hz, he⟩ := (p.comp (C c * X)).exists_root_norm_ge_coeff i (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  simp only [LinearMap.id_apply, Algebra.algebraMap_self, RingHom.id_apply, comp_C_mul_X_coeff,
    eval_comp, eval_mul, eval_C, eval_X] at he
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2)]
  apply (le_div_iff₀ (bit_pos _)).mpr
  rw [norm_mul, norm_pow, nc, bit_pow] at he
  exact he.trans (h _ (by rw [norm_mul, nc, hz.norm_eq_one, mul_one]))

lemma bound_of_coeff (h : ∀ i ≤ p.natDegree, ‖p.coeff i‖ ≤ bit(A - r*i)) :
    Bound p r (p.natDegree + A) := by
  intro z hz
  rw [eval_eq_sum_range]
  refine bitsum (by simpa using card_d _) (fun i hi => ?_)
  simpa using bitmul (h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (bitpow i hz)

lemma Bound.dilate {s} (h : Bound p r A) (hrs : r ≤ s) :
    Bound p s (p.natDegree + (A + (s-r) * p.natDegree)) := by
  refine bound_of_coeff (fun i hi => up (h.coeff i) ?_)
  have : (s-r)*i ≤ (s-r)*p.natDegree :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by linarith)
  linarith

lemma Bound.three {s B t} (h : Bound p r A) (k : Bound p s B)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Bound p (t*r + (1-t)*s) (p.natDegree + (t*A + (1-t)*B)) := by
  refine bound_of_coeff fun i _ => ?_
  rcases le_total (A - r*i) (B - s*i) with hle|hle
  · refine up (h.coeff i) ?_
    linear_combination (1-t) * hle
  · refine up (k.coeff i) ?_
    linear_combination t * hle

lemma Bound.diff {s} (h : Bound p r A) (hs : s ≤ r) {z : ℂ} (hz : ‖z‖ ≤ bit(s)) :
    ‖p.eval z - p.eval 0‖ ≤ bit(p.natDegree + (A+(s-r))) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine bitsum (by simpa using card_d _) (fun i hi => ?_)
  rcases i with _|i
  · simpa using (bit_pos (A+(s-r))).le
  rw [zero_pow (by simp), mul_zero, sub_zero]
  refine up (bitmul (h.coeff _) (bitpow _ hz)) ?_
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

private lemma eval_le_mahler (p : Polynomial ℂ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖p.eval z‖ ≤ bit(p.natDegree) * p.mahlerMeasure := by
  rw [eval_eq_sum_range]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), p.natDegree.choose i * p.mahlerMeasure := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans
        (p.norm_coeff_le_choose_mul_mahlerMeasure i)
    _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
      Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

private lemma mahler_le_eval (p : Polynomial ℂ) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ p.mahlerMeasure ≤ bit(p.natDegree) * ‖p.eval z‖ := by
  obtain ⟨i, -, hi⟩ := (Finset.range (p.natDegree + 1)).exists_max_image
    (fun i => ‖p.coeff i‖) ⟨0, by simp⟩
  obtain ⟨z, hz, he⟩ := p.exists_root_norm_ge_coeff i (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  refine ⟨z, hz.norm_eq_one.le, p.mahlerMeasure_le_sum_norm_coeff.trans ?_⟩
  rw [sum_over_range _ (by simp)]
  refine (Finset.sum_le_sum (fun j hj => (hi j hj).trans he)).trans ?_
  simpa using mul_le_mul_of_nonneg_right (card_d p.natDegree) (norm_nonneg (p.eval z))

lemma sync [Fintype I] (p : I → Polynomial ℂ) (x : I → ℂ) (hx : ∀ i, ‖x i‖ ≤ 1)
    (d : ℝ) (hd : ∑ i, ((p i).natDegree : ℝ) ≤ d) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧
      (∏ i, ‖(p i).eval (x i)‖) ≤ bit(2*d) * (∏ i, ‖(p i).eval z‖) := by
  let q := ∏ i, p i
  obtain ⟨z, hz, he⟩ := mahler_le_eval q
  refine ⟨z, hz, (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => eval_le_mahler _ _ (hx i))).trans ?_⟩
  let m : Polynomial ℂ →* ℝ :=
    ⟨⟨mahlerMeasure, mahlerMeasure_one⟩, mahlerMeasure_mul⟩
  have em : (∏ i, (p i).mahlerMeasure) = q.mahlerMeasure := (map_prod m p _).symm
  rw [Finset.prod_mul_distrib, ← bit_sum, em, ← norm_prod, ← eval_prod, two_mul, bit_add, mul_assoc]
  have hqd : (q.natDegree : ℝ) ≤ d :=
    le_trans (by exact_mod_cast natDegree_prod_le _ p) hd
  exact mul_le_mul (bit_mono hd)
    (he.trans (mul_le_mul_of_nonneg_right (bit_mono hqd) (norm_nonneg _)))
    q.mahlerMeasure_nonneg (bit_pos _).le

end Uni

variable {ι R S A : Type*} [CommRing R] [CommRing S] [CommRing A]

open MvPolynomial

/-- Restriction to the line x + t y, over a specified map. -/
def ray (f : R →+* S) (x y : ι → S) : MvPolynomial ι R →+* Polynomial S :=
  eval₂Hom (Polynomial.C.comp f)
    (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X)

lemma ray_C (f : R →+* S) (x y : ι → S) (r : R) :
    ray f x y (C r) = Polynomial.C (f r) := by simp [ray]

lemma ray_X (f : R →+* S) (x y : ι → S) (i : ι) :
    ray f x y (X i) = Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X := by simp [ray]

lemma hom_ray (f : R →+* S) (x y : ι → S) (g : Polynomial S →+* A) (p : MvPolynomial ι R) :
    g (ray f x y p) = eval₂Hom (g.comp (Polynomial.C.comp f))
      (fun i => g (Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X)) p := by
  refine RingHom.congr_fun (f := g.comp (ray f x y)) ?_ p
  apply ringHom_ext
  · simp [ray_C]
  · simp [ray_X]

lemma eval_ray (f : R →+* S) (x y : ι → S) (p : MvPolynomial ι R) (t : S) :
    (ray f x y p).eval t = eval₂Hom f (fun i => x i + y i * t) p := by
  refine RingHom.congr_fun (f := (Polynomial.evalRingHom t).comp (ray f x y)) ?_ p
  apply ringHom_ext
  · simp [ray_C]
  · simp [ray_X]

lemma map_ray (f : R →+* S) (x y : ι → S) (p : MvPolynomial ι R) (g : S →+* A) :
    (ray f x y p).map g = ray (g.comp f) (g ∘ x) (g ∘ y) p := by
  refine RingHom.congr_fun (f := (Polynomial.mapRingHom g).comp (ray f x y)) ?_ p
  apply ringHom_ext
  · simp [ray_C]
  · simp [ray_X]

open Shared.LinearNormalization in
lemma ray_algebraMap [Algebra R S] (x : ι → S) (y : ι → R) (p : MvPolynomial ι R) :
    ray (algebraMap R S) x (algebraMap R S ∘ y) p = line p x y :=
  rfl

lemma degree_map_le (f : R →+* S) (p : MvPolynomial ι R) :
    (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

lemma ray_map (f : R →+* S) (g : S →+* A) (x y : ι → A) (p : MvPolynomial ι R) :
    ray g x y (map f p) = ray (g.comp f) x y p := eval₂Hom_map_hom ..

lemma degree_ray_le (f : R →+* S) (x y : ι → S) (p : MvPolynomial ι R) :
    (ray f x y p).natDegree ≤ p.totalDegree := by
  rw [← RingHom.id_comp f, ← ray_map]
  exact (Shared.LinearNormalization.natDegree_line_le (map f p) x y).trans (degree_map_le _ _)

/-- Closed polydisc of radius 2^r. -/
def Disc (z : ι → ℂ) (r : ℝ) (x : ι → ℂ) : Prop :=
  ∀ i, ‖x i - z i‖ ≤ bit(r)

def Short (r : ℝ) (x : ι → ℂ) : Prop := ∀ i, ‖x i‖ ≤ bit(r)

def Bound (f : R →+* ℂ) (p : MvPolynomial ι R) (z : ι → ℂ) (r a : ℝ) : Prop :=
  ∀ x, Disc z r x → ‖eval₂Hom f x p‖ ≤ bit(a)

/-- Unit polydisc. -/
abbrev Small (f : R →+* ℂ) (p : MvPolynomial ι R) (a : ℝ) : Prop :=
  Bound f p 0 0 a

variable {f : R →+* ℂ} {p : MvPolynomial ι R} {z x : ι → ℂ} {r s a b : ℝ}

lemma Short.mono (h : Short r x) (hrs : r ≤ s) : Short s x := fun i => up (h i) hrs

lemma Disc.mono (h : Disc z r x) (hrs : r ≤ s) : Disc z s x := fun i => up (h i) hrs

lemma disc_self (z : ι → ℂ) (r) : Disc z r z := fun _ => by
  rw [sub_self, norm_zero]; positivity

lemma disc_zero : Disc 0 r x ↔ Short r x := by simp [Disc, Short]

lemma Disc.short (h : Disc z r x) (hz : Short s z) (hrs : r ≤ s) : Short (s+1) x :=
  fun i => by simpa using bitadd (up (h i) hrs) (hz i)

lemma Bound.mono (h : Bound f p z r a) (hab : a ≤ b) : Bound f p z r b :=
  fun _ hy => up (h _ hy) hab

lemma Bound.sub (h : Bound f p z r a) (hs : s ≤ r) : Bound f p z s a :=
  fun _ hy => h _ (hy.mono hs)

lemma Bound.center (h : Bound f p z r a) : ‖eval₂Hom f z p‖ ≤ bit(a) :=
  h _ (disc_self _ _)

lemma Bound.on_ray (h : Bound f p z r a) {v : ι → ℂ} (hv : ∀ i, ‖v i‖ ≤ 1) :
    Uni.Bound (ray f z v p) r a := by
  intro t ht
  rw [eval_ray]
  exact h _ (fun i => by
    simpa [norm_mul] using mul_le_mul (hv i) ht (norm_nonneg _) zero_le_one)

lemma Disc.ray (h : Disc z s x) :
    ∃ (v : ι → ℂ) (t : ℂ), (∀ i, ‖v i‖ ≤ 1) ∧ ‖t‖ ≤ bit(s) ∧
      x = fun i => z i + v i * t := by
  let t : ℂ := (bit(s) : ℝ)
  have nt : ‖t‖ = bit(s) := Complex.norm_of_nonneg (bit_pos _).le
  have t0 : t ≠ 0 := norm_pos_iff.mp (nt.symm ▸ bit_pos _)
  refine ⟨fun i => (x i - z i) / t, t, fun i => ?_, nt.le, ?_⟩
  · rw [norm_div, nt]
    exact (div_le_one (bit_pos _)).mpr (h i)
  · funext
    rw [div_mul_cancel₀ _ t0, add_sub_cancel]

lemma Bound.dilate (h : Bound f p z r a) (hrs : r ≤ s) :
    Bound f p z s (a + (1+s-r)*p.totalDegree) := by
  intro x hx
  obtain ⟨v, t, hv, ht, rfl⟩ := hx.ray
  rw [← eval_ray]
  refine up ((h.on_ray hv).dilate hrs _ ht) ?_
  have hd := (Nat.cast_le (α := ℝ)).mpr (degree_ray_le f z v p)
  have hr : 0 ≤ 1+s-r := by linarith
  linear_combination (1+s-r) * hd

lemma Bound.diff (h : Bound f p z r a) (hs : s ≤ r) (hx : Disc z s x) :
    ‖eval₂Hom f x p - eval₂Hom f z p‖ ≤ bit(a + p.totalDegree + (s-r)) := by
  obtain ⟨v, t, hv, ht, rfl⟩ := hx.ray
  have he := (h.on_ray hv).diff hs ht
  simp only [eval_ray, mul_zero, add_zero] at he
  refine up he ?_
  linarith [(Nat.cast_le (α := ℝ)).mpr (degree_ray_le f z v p)]

lemma Bound.three {t} (h : Bound f p z r a) (k : Bound f p z s b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Bound f p z (t*r + (1-t)*s) (t*a + (1-t)*b + p.totalDegree) := by
  intro x hx
  obtain ⟨v, u, hv, hu, rfl⟩ := hx.ray
  rw [← eval_ray]
  refine up ((h.on_ray hv).three (k.on_ray hv) ht ht' _ hu) ?_
  linarith [(Nat.cast_le (α := ℝ)).mpr (degree_ray_le f z v p)]

lemma Bound.eval_short (h : Small f p a) (hx : Short r x) (hr : 0 ≤ r) :
    ‖eval₂Hom f x p‖ ≤ bit(a + (1+r)*p.totalDegree) := by
  simpa only [sub_zero] using h.dilate hr _ (disc_zero.mpr hx)

lemma Bound.at_short (h : Small f p a) (hz : Short r z) (hr : 0 ≤ r) :
    Bound f p z 0 (a + (2+r)*p.totalDegree) := by
  intro x hx
  rw [show 2+r = 1+(r+1) by ring]
  exact h.eval_short (hx.short hz hr) (by positivity)

lemma Bound.coeff (h : Small f p a) (m : ι →₀ ℕ) :
    ‖f (coeff m p)‖ ≤ bit(a) := by
  obtain ⟨x, hx, he⟩ := (map f p).exists_root_norm_ge_coeff m (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  rw [coeff_map_apply, eval_map] at he
  refine he.trans (h _ (disc_zero.mpr ?_))
  intro i; simpa using (hx i).norm_eq_one.le

lemma card_supp [Finite ι] (p : MvPolynomial ι R) :
    (p.support.card : ℝ) ≤ bit(Nat.card ι * p.totalDegree) := by
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, mul_comm, ← bit_pow]
  exact ((Nat.cast_le (α := ℝ)).mpr (card_support_le p)).trans (by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (card_d _) _)

lemma bound_of_coeff [Finite ι]
    (h : ∀ m ∈ p.support, ‖f (coeff m p)‖ ≤ bit(a - r*m.degree)) :
    Bound f p 0 r (Nat.card ι * p.totalDegree + a) := by
  intro x hx
  rw [disc_zero] at hx
  conv_lhs => rw [p.as_sum, map_sum]
  refine bitsum (card_supp _) (fun m hm => ?_)
  rw [eval₂Hom_monomial]
  have hm' : ‖m.prod (fun i n => x i ^ n)‖ ≤ bit(r*m.degree) := by
    rw [Finsupp.degree_apply, Nat.cast_sum, Finset.mul_sum]
    exact bitprod (fun i _ => bitpow _ (hx i))
  simpa using bitmul (h _ hm) hm'

lemma small_of_coeff [Finite ι] (h : ∀ m, ‖f (coeff m p)‖ ≤ bit(a)) :
    Small f p (Nat.card ι * p.totalDegree + a) :=
  bound_of_coeff fun m _ => by simpa using h m

section Sync
variable [Fintype I]

lemma sync_coord (p : I → MvPolynomial ι R) (x : I → ι → ℂ)
    (hx : ∀ i, Disc z r (x i)) (c : ι) :
    ∃ y : I → ι → ℂ, (∀ i, Disc z r (y i)) ∧
      (∀ i k, y i c = y k c) ∧ (∀ i j, j ≠ c → y i j = x i j) ∧
      (∏ i, ‖eval₂Hom f (x i) (p i)‖) ≤
        bit(2 * ∑ i, ((p i).totalDegree : ℝ)) * (∏ i, ‖eval₂Hom f (y i) (p i)‖) := by
  classical
  let u i := Function.update (x i) c (z c)
  let a : ℂ := (bit(r) : ℝ)
  have na : ‖a‖ = bit(r) := Complex.norm_of_nonneg (bit_pos _).le
  have a0 : a ≠ 0 := norm_pos_iff.mp (na.symm ▸ bit_pos _)
  let v j := if j = c then a else (0:ℂ)
  let t i := (x i c - z c) / a
  have ht i : ‖t i‖ ≤ 1 := by
    rw [norm_div, na, div_le_one (bit_pos _)]
    exact hx i c
  have e i : (fun j => u i j + v j * t i) = x i := by
    funext j
    by_cases h : j = c
    · simp [u, v, t, h, mul_div_cancel₀ _ a0]
    · simp [u, v, h]
  obtain ⟨w, hw, he⟩ := Uni.sync (fun i => ray f (u i) v (p i)) t ht _
    (Finset.sum_le_sum (fun i _ => (Nat.cast_le (α := ℝ)).mpr (degree_ray_le ..)))
  simp only [eval_ray, e] at he
  refine ⟨fun i j => u i j + v j * w, ?_, by simp [u], ?_, he⟩
  · intro i j
    by_cases h : j = c
    · simpa [u, v, h, norm_mul, na] using mul_le_mul_of_nonneg_left hw (bit_pos r).le
    · simpa [u, v, h] using hx i j
  · intro i j h
    simp [u, v, h]

lemma factors_eval_aux (p : I → MvPolynomial ι R)
    (h : Bound f (∏ i, p i) z r a)
    (s : Finset ι) (x : I → ι → ℂ) (hx : ∀ i, Disc z r (x i))
    (hs : ∀ i k j, j ∉ s → x i j = x k j) :
    (∏ i, ‖eval₂Hom f (x i) (p i)‖) ≤
      bit(a + 2 * s.card * ∑ i, ((p i).totalDegree : ℝ)) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
      have : ∃ y, Disc z r y ∧ x = fun _ => y := by
        rcases isEmpty_or_nonempty I with he|⟨⟨i⟩⟩
        · exact ⟨z, disc_self _ _, Subsingleton.elim ..⟩
        · exact ⟨x i, hx i, funext (fun k => funext (fun j => hs k i j (by simp)))⟩
      obtain ⟨y, hy, rfl⟩ := this
      simpa [norm_prod] using h y hy
  | @insert c s hc ih =>
      obtain ⟨y, hy, syn, out, he⟩ := sync_coord (f := f) p x hx c
      have hs' (i k : I) (j) (hj : j ∉ s) : y i j = y k j := by
        by_cases hj' : j = c
        · rw [hj', syn i k]
        · rw [out i j hj', out k j hj', hs i k j (by simp [hj, hj'])]
      refine (he.trans (mul_le_mul_of_nonneg_left (ih y hy hs') (bit_pos _).le)).trans ?_
      rw [← bit_add, Finset.card_insert_of_notMem hc]
      push_cast
      apply bit_mono
      exact le_of_eq (by ring)

lemma factors_eval [Finite ι] (p : I → MvPolynomial ι R)
    (h : Bound f (∏ i, p i) z r a)
    (x : I → ι → ℂ) (hx : ∀ i, Disc z r (x i)) :
    (∏ i, ‖eval₂Hom f (x i) (p i)‖) ≤
      bit(a + 2 * Nat.card ι * ∑ i, ((p i).totalDegree : ℝ)) := by
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact factors_eval_aux p h _ x hx (by simp)
end Sync

structure Sharp (f : R →+* ℂ) (p : MvPolynomial ι R) (z : ι → ℂ) (r a : ℝ) : Prop where
  bound : Bound f p z r a
  attain : ∃ x, Disc z r x ∧ bit(a) ≤ ‖eval₂Hom f x p‖

lemma exists_sharp (hf : Function.Injective f) (hp : p ≠ 0) (z : ι → ℂ) (r : ℝ) :
    ∃ a, Sharp f p z r a := by
  let D (i) := Metric.closedBall (z i) bit(r)
  let g (x : ι → ℂ) := eval₂Hom f x p
  have cg : Continuous g := by
    simpa only [eval_map] using! (map f p).continuous_eval
  have comp : IsCompact {x | Disc z r x} := by
    simp only [Disc, ← dist_eq_norm_sub, ← Metric.mem_closedBall]
    exact isCompact_pi_infinite (fun _ => isCompact_closedBall ..)
  obtain ⟨x, hx, mx⟩ := comp.exists_isMaxOn ⟨z, disc_self _ _⟩ cg.norm.continuousOn
  have pos : 0 < ‖g x‖ := by
    by_contra! hn
    apply hp
    apply map_injective f hf
    rw [map_zero]
    apply MvPolynomial.funext_set D
    · exact fun i => infinite_of_mem_nhds (z i) (Metric.closedBall_mem_nhds _ (bit_pos _))
    · intro y hy
      rw [map_zero, eval_map]
      exact norm_le_zero_iff.mp ((mx (show Disc z r y from fun i =>
        by rw [← dist_eq_norm_sub]; exact hy i (Set.mem_univ i))).trans hn)
  have eq := Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) pos
  exact ⟨_, fun y hy => (mx hy).trans_eq eq.symm, x, hx, eq.le⟩

lemma Sharp.le (h : Sharp f p z r a) (hb : Bound f p z r b) : a ≤ b := by
  obtain ⟨x, hx, he⟩ := h.attain
  exact le_bit_iff.mp (he.trans (hb x hx))

lemma sum_sharp [Fintype I] [Finite ι] (p : I → MvPolynomial ι R) {c : I → ℝ}
    (h : ∀ i, Sharp f (p i) z r (c i))
    (hb : Bound f (∏ i, p i) z r a) :
    (∑ i, c i) ≤ a + 2 * Nat.card ι * ∑ i, ((p i).totalDegree : ℝ) := by
  choose x hx he using fun i => (h i).attain
  rw [← le_bit_iff, bit_sum]
  exact (Finset.prod_le_prod₀ (fun _ _ => (bit_pos _).le) (fun i _ => he i)).trans
    (factors_eval p hb x hx)

/-! ## Selecting a small integral factor -/

abbrev ic : ℤ →+* ℂ := Int.castRingHom ℂ

lemma degree_prod [IsDomain R] (p : I → MvPolynomial ι R) (hp : ∀ i, p i ≠ 0) (s : Finset I) :
    (∏ i ∈ s, p i).totalDegree = ∑ i ∈ s, (p i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, totalDegree_mul_of_isDomain (hp _)
        (Finset.prod_ne_zero_iff.mpr (fun _ _ => hp _)), ih]

lemma unit_degree [IsDomain R] (u : (MvPolynomial ι R)ˣ) :
    (u : MvPolynomial ι R).totalDegree = 0 := by
  have h := totalDegree_mul_of_isDomain u.ne_zero (u⁻¹).ne_zero
  simp at h
  omega

lemma factors (p : MvPolynomial ι ℤ) (hp : p ≠ 0) :
    ∃ (n : ℕ) (q : Fin n → MvPolynomial ι ℤ), p = ∏ i, q i ∧
      (∀ i, q i ≠ 0) ∧ (∀ i, 0 < (q i).totalDegree → Prime (q i)) := by
  obtain ⟨s, hs, u, e⟩ := UniqueFactorizationMonoid.exists_prime_factors p hp
  let l := (u : MvPolynomial ι ℤ) :: s.toList
  have H (i) : l.get i = u ∨ Prime (l.get i) := by
    rcases List.mem_cons.mp (List.get_mem l i) with h|h
    · exact .inl h
    · exact .inr (hs _ (Multiset.mem_toList.mp h))
  refine ⟨_, l.get, ?_, fun i => ?_, fun i => ?_⟩
  · rw [← List.prod_ofFn, List.ofFn_get]
    simpa [l, mul_comm] using e.symm
  · rcases H i with h|h
    · exact h.symm ▸ u.ne_zero
    · exact h.ne_zero
  · rcases H i with h|h
    · rw [h, unit_degree]
      exact fun h => (lt_irrefl _ h).elim
    · exact fun _ => h

lemma Bound.small_int_nonneg {p : MvPolynomial ι ℤ} (h : Small ic p a) (hp : p ≠ 0) : 0 ≤ a := by
  obtain ⟨m, hm⟩ := support_nonempty.mpr hp
  have h1 : 1 ≤ |MvPolynomial.coeff m p| := by
    have : 0 < |MvPolynomial.coeff m p| := abs_pos.mpr (mem_support_iff.mp hm)
    omega
  rw [← le_bit_iff, Real.rpow_zero]
  refine le_trans ?_ (h.coeff m)
  simp only [ic, Int.coe_castRingHom, Complex.norm_intCast]
  exact_mod_cast h1

lemma Bound.int_low {p : MvPolynomial ι ℤ} {S : ℝ}
    (h : Bound ic p z (-S) b) (hp : p ≠ 0) (hS : 1 ≤ S) (hz : Short S z) :
    -(5*S*p.totalDegree) ≤ b := by
  have h' : Small ic p (b + (1+(S+1)- -S)*p.totalDegree) := by
    intro x hx
    rw [disc_zero] at hx
    exact h.dilate (s := S+1) (by linarith) x
      (fun i => bitsub ((hx.mono (show 0 ≤ S by linarith)) i) (hz i))
  have hd := h'.small_int_nonneg hp
  nlinarith [Nat.cast_nonneg (α := ℝ) p.totalDegree]

/-- Input to an extraction recurrence step. -/
structure ExtractIn (D P S m : ℝ) (z : ι → ℂ) (p : MvPolynomial ι ℤ) : Prop where
  ne : p ≠ 0
  degree : (p.totalDegree : ℝ) ≤ D*m
  unit : Small ic p (D*m*P)
  ball : Bound ic p z (-S) (-(m*S/D))

structure Fitted (D P S : ℝ) (z : ι → ℂ) (q : MvPolynomial ι ℤ) : Prop where
  prime : Prime q
  pos : 0 < q.totalDegree
  unit : Small ic q (D^10 * q.totalDegree * P)
  ball : Bound ic q z (-S) (-(q.totalDegree * S / D^3))

lemma fit [Finite ι] {D P S m : ℝ} {p : MvPolynomial ι ℤ}
    (hd : 1000 ≤ D) (hn : (Nat.card ι : ℝ) ≤ D)
    (hp : 1 ≤ P) (hs : D^100 * P ≤ S) (hm : 1 ≤ m)
    (hz : Short S z) (h : ExtractIn D P S m z p) :
    ∃ q, Fitted D P S z q := by
  obtain ⟨n, q, rfl, qne, qpr⟩ := factors _ h.ne
  let d (i) := ((q i).totalDegree : ℝ)
  choose u hu using fun i => exists_sharp (f := ic) Int.cast_injective (qne i) 0 0
  choose v hv using fun i => exists_sharp (f := ic) Int.cast_injective (qne i) z (-S)
  have hd' : ∑ i, d i ≤ D*m := by
    simpa only [d, degree_prod q qne, Nat.cast_sum] using h.degree
  let w := S / (P * D^6)
  obtain ⟨i, _, hi⟩ : ∃ i ∈ Finset.univ, w * u i + v i < -(d i * S / D^3) := by
    apply Finset.exists_lt_of_sum_lt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.sum_div,
      ← Finset.sum_mul]
    refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left (sum_sharp q hu h.unit)
      (show 0 ≤ w by scl unfold [w] only [hs, hd, hp])) (sum_sharp q hv h.ball)) ?_
    have hdn : 0 ≤ ∑ i, d i := Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
    scl unfold [w, d] only [hd, hp, hs, hn, hm, hd', hdn]
  have hus := (hu i).bound.small_int_nonneg (qne i)
  have hvl := (hv i).bound.int_low (qne i) (by scl only [hd, hp, hs]) hz
  have hpos : 0 < (q i).totalDegree := by
    scl unfold [w, d] only [hd, hp, hs, hus, hvl, hi]
  refine ⟨q i, qpr i hpos, hpos, (hu i).bound.mono ?_, (hv i).bound.mono ?_⟩
  · scl unfold [w, d] only [hd, hp, hs, hus, hvl, hi, hpos]
  · refine le_trans ?_ hi.le
    exact le_add_of_nonneg_left (mul_nonneg (by scl unfold [w] only [hd, hp, hs]) hus)

end OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc
