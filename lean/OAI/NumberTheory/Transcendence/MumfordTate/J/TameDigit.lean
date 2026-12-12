module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Digits of tame characters: arithmetic

We identify eigenvalues with roots of unity of order dividing `m = p^b - 1`.
An exponent `c` for a root `x` means `x = ζ^c` where `ζ` is a fixed primitive
`m`th root. The information used is a **small** exponent `c` and a **small** exponent
`a` for its `p`th root. This records one signed digit
`h = (pa - c)/m`. Such certificates compose well at low degree;
and the individual digits at all Frobenius conjugates recover the original exponent.

We give also the mechanism to transfer vanishing by interpolation,
using this approximate homomorphism of digits.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Tame

variable {A : Type*} [CommGroup A]

/-- Small-exponent budget for the digit certificate. -/
def Within (p m D : ℕ) (a : ℤ) : Prop :=
  ((p - 1 : ℕ) : ℤ) * |a| ≤ (D : ℤ) * m

/-- A one-digit certificate. -/
def Digit (p m : ℕ) (ζ : A) (D : ℕ) (x : A) (h : ℤ) : Prop :=
  ∃ a c : ℤ, Within p m D a ∧ Within p m D c ∧
    c = (p : ℤ) * a - m * h ∧ x = ζ ^ c

/-- Conditions ensuring digits are read unambiguously. -/
structure RangeOK (p m : ℕ) (ζ : A) (D : ℕ) : Prop where
  primitive : IsPrimitiveRoot ζ m
  pos : 0 < m
  injective : Function.Injective (fun x : A => x ^ p)
  bound : 2 * D < p - 1

variable {p m : ℕ} {ζ : A} {D D' : ℕ}

theorem Within.mono {a : ℤ} (h : Within p m D a) (hle : D ≤ D') :
    Within p m D' a :=
  le_trans h (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by simp))

theorem Within.add {a a' : ℤ} (h : Within p m D a) (h' : Within p m D' a') :
    Within p m (D + D') (a + a') := by
  unfold Within
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le a a') (by simp))
  rw [Nat.cast_add, add_mul, mul_add]
  exact add_le_add h h'

theorem Within.neg {a : ℤ} (h : Within p m D a) :
    Within p m D (-a) := by simpa [Within] using h

theorem Within.lt {a : ℤ} (h : Within p m D a) (hd : D < p - 1) (hm : 0<m) :
    |a| < m := by
  exact lt_of_mul_lt_mul_left
    (lt_of_le_of_lt h (mul_lt_mul_of_pos_right (by exact_mod_cast hd) (by exact_mod_cast hm)))
    (by simp)

theorem RangeOK.unique (ok : RangeOK p m ζ D)
    {a a' : ℤ} (ha : Within p m D a) (ha' : Within p m D a') (he : ζ ^ a = ζ ^ a') :
    a = a' := by
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _)
    (Within.lt ?_ (two_mul D ▸ ok.bound) ok.pos) ?_
  · simpa only [sub_eq_add_neg] using ha.add ha'.neg
  · rw [dvd_abs, ← ok.primitive.zpow_eq_one_iff_dvd, zpow_sub, he, mul_inv_cancel]

private theorem carry
    {h a c : ℤ} (hz : IsPrimitiveRoot ζ m)
    (hc : c = (p : ℤ) * a - m * h) :
    ζ ^ c = (ζ ^ a) ^ p := by
  rw [hc, zpow_sub, zpow_mul _ _ h, hz.zpow_eq_one, one_zpow, inv_one, mul_one,
    mul_comm, zpow_mul, zpow_natCast]

namespace Digit

variable {x x' : A} {h h' : ℤ}

theorem mk {a : ℤ} (hz : IsPrimitiveRoot ζ m)
    (ha : Within p m D a) (hc : Within p m D ((p : ℤ) * a - m * h))
    (hx : x = (ζ ^ a) ^ p) :
    Digit p m ζ D x h :=
  ⟨_, _, ha, hc, rfl, hx.trans (carry hz (h := h) rfl).symm⟩

theorem mono (d : Digit p m ζ D x h) (hle : D ≤ D') :
    Digit p m ζ D' x h :=
  let ⟨_, _, ha, hc, e, hx⟩ := d
  ⟨_, _, ha.mono hle, hc.mono hle, e, hx⟩

theorem mul (d : Digit p m ζ D x h) (d' : Digit p m ζ D' x' h') :
    Digit p m ζ (D + D') (x * x') (h + h') := by
  obtain ⟨_, _, ha, hc, rfl, rfl⟩ := d
  obtain ⟨_, _, ha', hc', rfl, rfl⟩ := d'
  exact ⟨_, _, ha.add ha', hc.add hc', by ring, (zpow_add _ _ _).symm⟩

theorem one : Digit p m ζ D 1 0 :=
  have h : Within p m D 0 := by simp [Within]; exact mul_nonneg (by simp) (by simp)
  ⟨0, 0, h, h, by simp, (zpow_zero _).symm⟩

theorem inv (d : Digit p m ζ D x h) : Digit p m ζ D x⁻¹ (-h) := by
  obtain ⟨_, _, ha, hc, rfl, rfl⟩ := d
  exact ⟨_, _, ha.neg, hc.neg, by ring, (zpow_neg _ _).symm⟩

theorem unique (d : Digit p m ζ D x h) (d' : Digit p m ζ D x h') (ok : RangeOK p m ζ D) :
    h = h' := by
  obtain ⟨a, c, ha, hc, e, rfl⟩ := d
  obtain ⟨a', c', ha', hc', e', he⟩ := d'
  obtain rfl := ok.unique hc hc' he
  obtain rfl := ok.unique ha ha' (ok.injective ((carry ok.primitive e).symm.trans
    (carry ok.primitive e')))
  exact mul_left_cancel₀ (by exact_mod_cast ok.pos.ne') (sub_right_inj.mp (e.symm.trans e'))

theorem pow_eq_one (d : Digit p m ζ D x h) (hz : IsPrimitiveRoot ζ m) :
    x ^ m = 1 := by
  obtain ⟨_, _, _, _, _, rfl⟩ := d
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, hz.zpow_eq_one, one_zpow]

end Digit

open Finset in
/-- Individual digits at all conjugates recover the eigenvalue. -/
theorem RangeOK.reconstruct (ok : RangeOK p m ζ D)
    {b : ℕ} (hm : p ^ b = m + 1) {x : ℕ → A} {h : ℕ → ℤ}
    (hs : ∀ i, x (i + 1) ^ p = x i) (hb : x b = x 0)
    (d : ∀ i, Digit p m ζ D (x i) (h i)) :
    ∏ i ∈ range b, (ζ ^ (p ^ i)) ^ (h i) = x 0 := by
  choose a c ha hc he hx using d
  have step (i : ℕ) : (m : ℤ) * h i = p * c (i + 1) - c i := by
    have eq : ζ ^ c (i + 1) = ζ ^ a i := by
      apply ok.injective
      change (ζ ^ _) ^ p = (ζ ^ _) ^ p
      rw [← hx, hs, ← carry ok.primitive (he i), ← hx]
    rw [ok.unique (hc _) (ha _) eq, he i]
    abel
  have wrap : c b = c 0 := ok.unique (hc _) (hc _) (by rw [← hx, ← hx, hb])
  let w (k : ℕ) := ∑ i ∈ range k, (p : ℤ) ^ i * h i
  have prefixEq (k : ℕ) :
      ∏ i ∈ range k, (ζ ^ (p ^ i)) ^ (h i) = ζ ^ (w k) := by
    induction k with
    | zero => simp [w]
    | succ k ih =>
      rw [prod_range_succ, ih]
      unfold w
      rw [sum_range_succ, zpow_add, zpow_mul, ← Nat.cast_pow, zpow_natCast]
  rw [prefixEq, hx]
  congr 1
  apply mul_left_cancel₀ (show (m : ℤ) ≠ 0 by exact_mod_cast ok.pos.ne')
  calc
    _ = ∑ i ∈ range b, ((p : ℤ) ^ (i + 1) * c (i + 1) - p ^ i * c i) := by
      unfold w
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_left_comm, step, mul_sub, ← mul_assoc, pow_succ]
    _ = _ := by
      rw [sum_range_sub (fun i => (p : ℤ) ^ i * c i), wrap, ← Nat.cast_pow, hm]
      simp only [Nat.cast_add, Nat.cast_one]
      ring

/-! ## Interpolation -/

variable {k : Type*} [Field k]

noncomputable def digitGraph (p m : ℕ) (ξ t : kˣ) (D : ℕ) :
    Submodule k ((ℕ → k) × k) :=
  Submodule.span k
    {z | ∃ (x : kˣ) (h : ℤ), Digit p m ξ D x h ∧ z = ((fun i => (x ^ i).val), (t ^ h).val)}

/-- Interpolate sequences by sending power sequences to monomials
given by the corresponding digit, then taking linear span. -/
def Joined (p m : ℕ) (ξ t : kˣ) (D : ℕ) (f : ℕ → k) (y : k) : Prop :=
  (f, y) ∈ digitGraph p m ξ t D

variable {ξ t : kˣ}

theorem Digit.joined {x : kˣ} {h : ℤ} (d : Digit p m ξ D x h) :
    Joined p m ξ t D (fun i => (x ^ i).val) (t ^ h).val :=
  Submodule.subset_span (s := {z | ∃ (x : kˣ) (h : ℤ), Digit p m ξ D x h ∧
    z = ((fun i => (x ^ i).val), (t ^ h).val)}) ⟨_, _, d, rfl⟩

namespace Joined
variable {y y' : k} {f f' : ℕ → k}

theorem mono (hf : Joined p m ξ t D f y) (hle : D ≤ D') :
    Joined p m ξ t D' f y := by
  apply Submodule.span_mono _ hf
  rintro _ ⟨_, _, d, rfl⟩
  exact ⟨_, _, d.mono hle, rfl⟩

theorem mul (hf : Joined p m ξ t D f y) (hf' : Joined p m ξ t D' f' y') :
    Joined p m ξ t (D + D') (fun i => f i * f' i) (y * y') := by
  have le : digitGraph p m ξ t D * digitGraph p m ξ t D' ≤ digitGraph p m ξ t (D + D') := by
    unfold digitGraph
    rw [Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨x, h, d, rfl⟩, _, ⟨x', h', d', rfl⟩, rfl⟩
    refine ⟨_, _, d.mul d', Prod.ext (funext fun i => ?_) ?_⟩
    · simp [mul_pow]
    · simp [zpow_add]
  exact le (Submodule.mul_mem_mul hf hf')

theorem mul_left (hf : Joined p m ξ t D f y) (c : k) :
    Joined p m ξ t D (fun i => c * f i) (c * y) :=
  Submodule.smul_mem _ c hf

theorem mul_right (hf : Joined p m ξ t D f y) (c : k) :
    Joined p m ξ t D (fun i => f i * c) (y * c) := by
  simpa only [mul_comm c] using hf.mul_left c

theorem const (c : k) : Joined p m ξ t D (fun _ => c) c := by
  simpa using (Digit.one (p := p) (m := m) (ζ := ξ) (D := D)).joined (t := t) |>.mul_left c

theorem add (hf : Joined p m ξ t D f y) (hf' : Joined p m ξ t D f' y') :
    Joined p m ξ t D (fun i => f i + f' i) (y + y') :=
  Submodule.add_mem _ hf hf'

theorem pow (hf : Joined p m ξ t D f y) (n : ℕ) :
    Joined p m ξ t (n * D) (fun i => f i ^ n) (y ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const 1
  | succ n ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul hf

variable {σ : Type*}

theorem prod {s : Finset σ} {g : σ → ℕ → k} {u : σ → k} {d : σ → ℕ}
    (h : ∀ j ∈ s, Joined p m ξ t (d j) (g j) (u j)) :
    Joined p m ξ t (∑ j ∈ s, d j) (fun i => ∏ j ∈ s, g j i) (∏ j ∈ s, u j) := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.prod_empty]; exact const 1
  | @cons j s _ ih =>
    simp only [Finset.prod_cons, Finset.sum_cons]
    exact (h j (by simp)).mul (ih (fun l hl => h l (by simp [hl])))

theorem sum {s : Finset σ} {g : σ → ℕ → k} {u : σ → k}
    (h : ∀ j ∈ s, Joined p m ξ t D (g j) (u j)) :
    Joined p m ξ t D (fun i => ∑ j ∈ s, g j i) (∑ j ∈ s, u j) := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @cons j s _ ih =>
    simp only [Finset.sum_cons]
    exact (h j (by simp)).add (ih (fun l hl => h l (by simp [hl])))

theorem eval₂ {R : Type*} [CommSemiring R]
    (P : MvPolynomial σ R) (c : R →+* k) {g : ℕ → σ → k} {u : σ → k}
    (h : ∀ j, Joined p m ξ t D (fun i => g i j) (u j)) :
    Joined p m ξ t (P.totalDegree * D)
      (fun i => P.eval₂ c (g i)) (P.eval₂ c u) := by
  simp only [MvPolynomial.eval₂_eq]
  apply sum
  intro d hd
  apply mul_left
  refine mono (prod (d := fun j => d j * D) fun j _ => (h j).pow (d j)) ?_
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right D (MvPolynomial.le_totalDegree hd)

private theorem power_independent (k : Type*) [Field k] :
    LinearIndependent k (fun x : kˣ => fun i : ℕ => (x ^ i).val) := by
  let φ (x : kˣ) : Multiplicative ℕ →* k :=
    { toFun := fun i => (x ^ i.toAdd).val
      map_one' := by simp
      map_mul' := by simp [pow_add] }
  have hi : Function.Injective φ := by
    intro x y h
    refine Units.ext ?_
    simpa [φ] using DFunLike.congr_fun h (Multiplicative.ofAdd 1)
  exact (linearIndependent_monoidHom (Multiplicative ℕ) k).comp φ hi

theorem functional (ok : RangeOK p m ξ D) (t : kˣ) :
    ∃ L : (ℕ → k) →ₗ[k] k, ∀ ⦃f y⦄, Joined p m ξ t D f y → L f = y := by
  let w : kˣ → k := fun x =>
    (t ^ (Classical.epsilon (Digit p m ξ D x))).val
  obtain ⟨L, hL⟩ := ((Module.Basis.span (power_independent k)).constr k w).exists_extend
  refine ⟨L, fun f y h => ?_⟩
  suffices digitGraph p m ξ t D ≤ L.graph by exact ((L.mem_graph_iff _).mp (this h)).symm
  apply Submodule.span_le.mpr
  rintro _ ⟨x, e, d, rfl⟩
  have : L (fun i => (x ^ i).val) = w x := by
    have e' := DFunLike.congr_fun hL (Module.Basis.span (power_independent k) x)
    rw [Module.Basis.constr_basis, Module.Basis.span_apply] at e'
    exact e'
  have he := Digit.unique (Classical.epsilon_spec (p := Digit p m ξ D x) ⟨_, d⟩) d ok
  dsimp only [w] at this
  rw [he] at this
  exact (L.mem_graph_iff _).mpr this.symm

theorem unique (hf : Joined p m ξ t D f y) (hf' : Joined p m ξ t D f y')
    (ok : RangeOK p m ξ D) : y = y' :=
  let ⟨_, hL⟩ := functional ok t
  (hL hf).symm.trans (hL hf')

end Joined

theorem RangeOK.of_le (ok : RangeOK p m ζ D) (hle : D' ≤ D) :
    RangeOK p m ζ D' :=
  ⟨ok.primitive, ok.pos, ok.injective, lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle) ok.bound⟩

end OAI.NumberTheory.Transcendence.MumfordTate.J.Tame
