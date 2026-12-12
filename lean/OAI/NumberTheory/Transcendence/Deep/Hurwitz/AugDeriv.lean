module

public import Mathlib.RingTheory.DividedPowers.Basic
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Building divided powers by integration

An augmented differential ring with the property that the pair
(augmentation, derivative) is a bijection has a canonical way to
lift divided powers along the augmentation, namely by integration!

We will use this for Hurwitz polynomials over a PD ring.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence
open Finset

/-- An augmentation and derivation with the "initial value" bijectivity. -/
public structure AugDeriv (A B : Type*) [CommRing A] [CommRing B] where
  aug : A →+* B
  D : Derivation ℤ A A
  bij : Function.Bijective (fun x => (aug x, D x))

namespace AugDeriv

variable {A B : Type*} [CommRing A] [CommRing B]
  (s : AugDeriv A B) {J : Ideal B} (p : DividedPowers J)

public lemma ext {x y : A} (h : s.aug x = s.aug y) (k : s.D x = s.D y) : x = y :=
  s.bij.injective (Prod.ext h k)

def integ (b : B) (y : A) : A := (s.bij.surjective (b, y)).choose

lemma integ_spec (b : B) (y : A) :
    s.aug (s.integ b y) = b ∧ s.D (s.integ b y) = y :=
  Prod.mk.inj (s.bij.surjective (b, y)).choose_spec

def γ : ℕ → A → A
  | 0, x => s.integ (p 0 (s.aug x)) 0
  | n+1, x => s.integ (p (n+1) (s.aug x)) (γ n x * s.D x)

lemma aug_γ (n : ℕ) (x) : s.aug (s.γ p n x) = p n (s.aug x) := by
  cases n <;> rw [γ] <;> exact (integ_spec ..).1

lemma D_γ_zero (x) : s.D (s.γ p 0 x) = 0 := by
  rw [γ]; exact (integ_spec ..).2

lemma D_γ (n : ℕ) (x) : s.D (s.γ p (n+1) x) = s.γ p n x * s.D x := by
  rw [γ]; exact (integ_spec ..).2

lemma zero {x} (h : s.aug x ∈ J) : s.γ p 0 x = 1 := by
  apply s.ext
  · rw [aug_γ, p.dpow_zero h, map_one]
  · rw [D_γ_zero]; simp

lemma null (n) {x} (h : s.aug x ∉ J) : s.γ p n x = 0 := by
  induction n with
  | zero => exact s.ext (by rw [aug_γ, p.dpow_null h, map_zero]) (by rw [D_γ_zero, map_zero])
  | succ n ih =>
    exact s.ext (by rw [aug_γ, p.dpow_null h, map_zero])
      (by rw [D_γ, ih, zero_mul, map_zero])

lemma one {x} (h : s.aug x ∈ J) : s.γ p 1 x = x := by
  apply s.ext
  · rw [aug_γ, p.dpow_one h]
  · rw [D_γ, zero _ _ h, one_mul]

lemma add (n) {x y} (h : s.aug x ∈ J) (k : s.aug y ∈ J) :
    s.γ p n (x+y) = ∑ a ∈ antidiagonal n, s.γ p a.1 x * s.γ p a.2 y := by
  induction n with
  | zero => simp [s.zero p h, s.zero p k, s.zero p (x := x+y) (by rw [map_add]; exact add_mem h k)]
  | succ n ih =>
    apply s.ext
    · simp only [aug_γ, map_add, map_sum, map_mul]
      exact p.dpow_add h k
    rw [D_γ, ih, map_add, map_sum]
    simp only [Derivation.leibniz, smul_eq_mul]
    rw [sum_add_distrib]
    conv_rhs =>
      lhs; rw [Finset.Nat.sum_antidiagonal_succ']
    conv_rhs =>
      rhs; rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [D_γ_zero, mul_zero, zero_add, D_γ]
    rw [← sum_add_distrib, sum_mul]
    exact sum_congr rfl (by intros; ring)

lemma mul_γ (m n) {x} (h : s.aug x ∈ J) :
    s.γ p m x * s.γ p n x = (m+n).choose m * s.γ p (m+n) x := by
  induction m generalizing n with
  | zero => simp [zero _ _ h]
  | succ m ihm =>
    induction n with
    | zero => simp [zero _ _ h]
    | succ n ihn =>
      apply s.ext
      · rw [map_mul, map_mul, map_natCast, aug_γ, aug_γ, aug_γ]
        exact p.mul_dpow h
      specialize ihm (n+1)
      rw [Derivation.leibniz, Derivation.leibniz, Derivation.map_natCast]
      rw [D_γ, D_γ, Nat.add_succ (m+1) n, D_γ, Nat.choose_succ_succ, Nat.cast_add]
      rw [show m+(n+1) = m+1+n by omega] at ihm
      simp only [smul_eq_mul]
      linear_combination (s.D x) * ihm + (s.D x) * ihn

lemma mul (n) (a : A) {x} (h : s.aug x ∈ J) :
    s.γ p n (a*x) = a^n * s.γ p n x := by
  induction n with
  | zero =>
    rw [zero, zero _ _ h, pow_zero, one_mul]
    rw [map_mul]; exact Ideal.mul_mem_left _ _ h
  | succ n ih =>
    apply s.ext
    · rw [aug_γ, map_mul, p.dpow_mul h, map_mul, map_pow, aug_γ]
    rw [D_γ, ih, Derivation.leibniz, Derivation.leibniz, D_γ, Derivation.leibniz_pow]
    simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul]
    have e := s.mul_γ p 1 n h
    rw [one _ _ h, add_comm 1 n, Nat.choose_one_right] at e
    linear_combination a^n * (s.D a) * e

lemma comp (m) {n x} (hn : n ≠ 0) (h : s.aug x ∈ J) :
    s.γ p m (s.γ p n x) = m.uniformBell n * s.γ p (m*n) x := by
  induction m with
  | zero =>
    rw [zero, zero_mul, Nat.uniformBell_zero_left, Nat.cast_one, one_mul, zero _ _ h]
    rw [aug_γ]
    exact p.dpow_mem hn h
  | succ m ih =>
    apply s.ext
    · rw [aug_γ, aug_γ, map_mul, map_natCast, aug_γ]
      exact p.dpow_comp hn h
    obtain _ | n := n
    · exact (hn rfl).elim
    rw [D_γ, D_γ, ih, Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero]
    rw [Nat.uniformBell_succ_left, Nat.succ_mul, ← add_assoc _ n 1,
      Nat.add_sub_cancel, Nat.add_sub_cancel, D_γ, ← Nat.choose_symm_add, Nat.cast_mul, smul_eq_mul]
    linear_combination (m.uniformBell (n+1) : A) * (s.D x) * s.mul_γ p (m*(n+1)) n h

variable {I : Ideal A}

/-- Divided powers lifted along the augmentation. -/
public def lift (hI : I = J.comap s.aug) : DividedPowers I where
  dpow := s.γ p
  dpow_null := by cases hI; exact fun {n} => null _ _ n
  dpow_zero := by cases hI; exact fun hx => zero _ _ hx
  dpow_one := by cases hI; exact fun hx => one _ _ hx
  dpow_mem := by
    cases hI
    intro n x hn hx
    rw [Ideal.mem_comap, aug_γ]
    exact p.dpow_mem hn hx
  dpow_add := by cases hI; exact fun h k => add _ _ _ h k
  dpow_mul := by cases hI; exact fun h => mul _ _ _ _ h
  mul_dpow := by cases hI; exact fun h => mul_γ _ _ _ _ h
  dpow_comp := by cases hI; exact fun hn h => comp _ _ _ hn h

variable (hI : I = J.comap s.aug)

public lemma aug_lift (n) (x) :
    s.aug (s.lift p hI n x) = p n (s.aug x) :=
  aug_γ ..

public lemma D_lift (n) (x) :
    s.D (s.lift p hI (n+1) x) = s.lift p hI n x * s.D x :=
  D_γ ..

public lemma unique (q : DividedPowers I)
    (ha : ∀ n x, x ∈ I → s.aug (q n x) = p n (s.aug x))
    (hd : ∀ n x, x ∈ I → s.D (q (n+1) x) = q n x * s.D x) :
    q = s.lift p hI := by
  ext n x hx
  induction n with
  | zero => rw [q.dpow_zero hx, (s.lift p hI).dpow_zero hx]
  | succ n ih =>
    exact s.ext (by rw [ha _ _ hx, aug_lift]) (by rw [hd _ _ hx, D_lift, ih])

end AugDeriv
end OAI.NumberTheory.Transcendence
