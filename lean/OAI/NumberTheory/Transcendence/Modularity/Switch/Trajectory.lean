module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Algebra.Polynomial.Lifts

/-!
# Polynomial trajectories on the Klein cover

This computation gives a rational one-parameter family with prescribed
initial value, and allows lifting every point on the initial cover to
a polynomial section on this family.

We draw straight lines on the cover along a canonical vector field,
and descend the invariants by checking a closed differential system.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Switch

inductive Kind
| three
| five

namespace Kind

def p : Kind → ℕ
| three => 3
| five => 5

def m : Kind → ℕ
| three => 3
| five => 11

def n : Kind → ℕ
| three => 2
| five => 10

def scale : Kind → ℕ
| three => 64
| five => 1728
variable {R : Type*} [CommRing R]

def W (k : Kind) (u v : R) : R :=
  match k with
  | three => v*(u^3 - v^3)
  | five => u*v*(u^10 - 11*u^5*v^5 - v^10)

def c₄ (k : Kind) (u v : R) : R :=
  match k with
  | three => u^4 + 8*u*v^3
  | five => u^20 + 228*u^15*v^5 + 494*u^10*v^10 - 228*u^5*v^15 + v^20

def c₆ (k : Kind) (u v : R) : R :=
  match k with
  | three => u^6 - 20*u^3*v^3 - 8*v^6
  | five => u^30 - 522*u^25*v^5 - 10005*u^20*v^10 - 10005*u^10*v^20 + 522*u^5*v^25 + v^30

def du (k : Kind) (u v : R) : R :=
  match k with
  | three => u^3 - 4*v^3
  | five => u^11 - 66*u^6*v^5 - 11*u*v^10

def dv (k : Kind) (u v : R) : R :=
  match k with
  | three => -3*u^2*v
  | five => -11*u^10*v + 66*u^5*v^6 + v^11

theorem klein (k : Kind) (u v : R) :
    k.c₄ u v ^ 3 - k.c₆ u v ^ 2 = k.scale * k.W u v ^ k.p := by
  cases k <;> simp [c₄,c₆,W,p,scale] <;> ring

theorem determinant (k : Kind) (u v : R) :
    v*k.du u v - u*k.dv u v = (k.m+1 : R)*k.W u v := by
  cases k <;> simp [du,dv,W,m] <;> ring

section

variable {A : Type*} [CommRing A] [Algebra A R]
variable (k : Kind) (D : Derivation A R R)

private theorem der_nat (x : ℕ) [x.AtLeastTwo] : D ofNat(x) = 0 := by
  simpa only [map_ofNat] using D.map_algebraMap (ofNat(x) : A)

attribute [local simp] der_nat

theorem der_W (u v : R) :
    D (k.W u v) = D v * k.du u v - D u * k.dv u v := by
  cases k <;>
    simp [W, du, dv, D.leibniz, D.leibniz_pow] <;> ring

variable {s u v : R} (hu : D u = s*u + k.du u v) (hv : D v = s*v + k.dv u v)
include hu hv

theorem der_du : D (k.du u v) = k.m * (s*k.du u v + k.c₄ u v * u) := by
  cases k <;> simp [du, D.leibniz, D.leibniz_pow, hu, hv, dv, c₄, m] <;> ring

theorem der_dv : D (k.dv u v) = k.m * (s*k.dv u v + k.c₄ u v * v) := by
  cases k <;> simp [du, D.leibniz, D.leibniz_pow, hu, hv, dv, c₄, m] <;> ring

theorem der_c₄ : D (k.c₄ u v) = 2 * k.n * (s*k.c₄ u v + k.c₆ u v) := by
  cases k <;> simp [du, D.leibniz, D.leibniz_pow, hu, hv, dv, c₄, c₆, n] <;> ring

theorem der_c₆ : D (k.c₆ u v) = 3 * k.n * (s*k.c₆ u v + k.c₄ u v ^ 2) := by
  cases k <;> simp [du, D.leibniz, D.leibniz_pow, hu, hv, dv, c₄, c₆, n] <;> ring

end

theorem odd (k : Kind) : Odd k.p := by cases k <;> decide
theorem m_pos (k : Kind) : 0 < k.m := by cases k <;> decide
theorem n_pos (k : Kind) : 0 < k.n := by cases k <;> decide

variable {S : Type*} [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
theorem map_W (k : Kind) (f : F) (u v : R) :
    f (k.W u v) = k.W (f u) (f v) := by cases k <;> simp [map_ofNat, W]

theorem map_du (k : Kind) (f : F) (u v : R) :
    f (k.du u v) = k.du (f u) (f v) := by cases k <;> simp [map_ofNat, du]

theorem map_dv (k : Kind) (f : F) (u v : R) :
    f (k.dv u v) = k.dv (f u) (f v) := by cases k <;> simp [map_ofNat, dv]

theorem map_c₄ (k : Kind) (f : F) (u v : R) :
    f (k.c₄ u v) = k.c₄ (f u) (f v) := by cases k <;> simp [map_ofNat, c₄]

theorem map_c₆ (k : Kind) (f : F) (u v : R) :
    f (k.c₆ u v) = k.c₆ (f u) (f v) := by cases k <;> simp [map_ofNat, c₆]

theorem common {K : Type*} [Field K] [CharZero K] (k : Kind) {u v : K}
    (hw : k.W u v = 0) (hc : k.c₄ u v = 0) : u = 0 ∧ v = 0 := by
  cases k <;> simp [W,c₄] at *
  · rcases hw with rfl|h
    · simpa using hc
    · have : u = 0 := by by_contra hn; grobner
      exact ⟨this, by simpa [this] using h⟩
  rcases hw with (rfl|rfl)|h
  · simpa using hc
  · simpa using hc
  have e : u^10*v^10 = 0 := by
    linear_combination
      (hc - (u^10 + 239*u^5*v^5 - v^10) * h) / 3125
  simp only [mul_eq_zero, pow_eq_zero_iff (by decide : 10 ≠ 0)] at e
  rcases e with rfl|rfl <;> simpa using hc

end Kind

open Polynomial

@[ext]
structure Trajectory (K : Type*) [Field K] where
  w : K[X]
  s : K[X]
  c : K[X]
  d : K[X]

namespace Trajectory

variable {K L : Type*} [Field K] [Field L]

@[mk_iff]
structure Sol (T : Trajectory K) (k : Kind) (c d : K) : Prop where
  nonsing : c^3 - d^2 ≠ 0
  w₀ : T.w.eval 0 = 1
  s₀ : T.s.eval 0 = 0
  c₀ : T.c.eval 0 = c
  d₀ : T.d.eval 0 = d
  dw : derivative T.w = (k.m+1 : K[X]) * T.s
  ds : T.w * derivative T.s = k.m * (T.s^2 - T.c)
  dc : T.w * derivative T.c = 2*k.n*(T.s*T.c + T.d)
  dd : T.w * derivative T.d = 3*k.n*(T.s*T.d + T.c^2)
  klein : T.c^3 - T.d^2 = C (c^3 - d^2) * T.w^k.p
  cop : IsCoprime T.w T.c

@[simps]
def map (T : Trajectory K) (f : K →+* L) : Trajectory L :=
  ⟨T.w.map f, T.s.map f, T.c.map f, T.d.map f⟩

variable {T : Trajectory K} {k : Kind} {c d : K}

theorem sol_map_iff (f : K →+* L) :
    (T.map f).Sol k (f c) (f d) ↔ T.Sol k c d := by
  rw [sol_iff, sol_iff]
  conv_rhs =>
    simp only [ne_eq, ← (map_injective f f.injective).eq_iff, ← f.injective.eq_iff]
  have e (p : K[X]) : (p.map f).eval 0 = f (p.eval 0) := by
    conv_lhs => rw [← map_zero f, eval_map_apply]
  simp only [ne_eq, map_w, map_s, map_c, map_d, derivative_map, isCoprime_map, e,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_natCast, Polynomial.map_ofNat, Polynomial.map_one, map_C,
    _root_.map_sub, _root_.map_pow, _root_.map_zero, _root_.map_one]

theorem Sol.map (h : T.Sol k c d) (f : K →+* L) :
    (T.map f).Sol k (f c) (f d) :=
  (sol_map_iff _).2 h

variable [CharZero K]

theorem Sol.unique {U : Trajectory K} (h : T.Sol k c d) (g : U.Sol k c d) : T = U := by
  have cop : IsCoprime X T.w := by
    rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff, coeff_zero_eq_eval_zero, h.w₀]
    exact one_ne_zero
  suffices ∀ n : ℕ, X^n ∣ T.w - U.w ∧ X^n ∣ T.s - U.s ∧
      X^n ∣ T.c - U.c ∧ X^n ∣ T.d - U.d by
    simp only [X_pow_dvd_iff, coeff_sub, sub_eq_zero] at this
    ext n <;> specialize this (n+1)
    · exact this.1 n n.lt_succ_self
    · exact this.2.1 n n.lt_succ_self
    · exact this.2.2.1 n n.lt_succ_self
    · exact this.2.2.2 n n.lt_succ_self
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    let f := Ideal.Quotient.mk (Ideal.span {(X^n : K[X])})
    have q {p r : K[X]} : f p = f r ↔ X^n ∣ p - r :=
      Ideal.Quotient.eq.trans Ideal.mem_span_singleton
    simp only [← q] at ih
    obtain ⟨a, b, c', d'⟩ := ih
    have step {p r : K[X]} (h₁ : p.eval 0 = r.eval 0)
        (h₂ : f (T.w * derivative p) = f (U.w * derivative r)) :
        X^(n+1) ∣ p - r := by
      rw [_root_.map_mul, _root_.map_mul, ← a, ← _root_.map_mul, ← _root_.map_mul,
        q, ← mul_sub, ← derivative_sub] at h₂
      have hd := X_pow_dvd_iff.mp (cop.pow_left.dvd_of_dvd_mul_left h₂)
      rw [X_pow_dvd_iff]
      rintro (_|i) hi
      · simp [coeff_zero_eq_eval_zero, h₁]
      specialize hd i (Nat.lt_of_succ_lt_succ hi)
      rw [coeff_derivative] at hd
      exact (mul_eq_zero.mp hd).resolve_right (by exact_mod_cast i.succ_ne_zero)
    refine ⟨step (h.w₀.trans g.w₀.symm) ?_, step (h.s₀.trans g.s₀.symm) ?_,
      step (h.c₀.trans g.c₀.symm) ?_, step (h.d₀.trans g.d₀.symm) ?_⟩
    · rw [h.dw,g.dw]; simp [a,b]
    · rw [h.ds,g.ds]; simp [b,c']
    · rw [h.dc,g.dc]; simp [b,c',d']
    · rw [h.dd,g.dd]; simp [b,c',d']

theorem descend [Algebra L K] [IsGalois L K] {a b : L}
    (h : T.Sol k (algebraMap L K a) (algebraMap L K b)) :
    ∃ U : Trajectory L, U.Sol k a b := by
  have step (π : Trajectory K → K[X])
      (hπ : ∀ (f : K →+* K), π (T.map f) = (π T).map f) :
      ∃ p, Polynomial.map (algebraMap L K) p = π T := by
    rw [← mem_lifts, lifts_iff_coeff_lifts]
    intro i
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2
    intro f
    have e : T.map f.toRingEquiv.toRingHom = T := by
      refine Sol.unique ?_ h
      simpa using h.map f.toRingEquiv.toRingHom
    change f.toRingEquiv.toRingHom _ = _
    rw [← coeff_map, ← hπ, e]
  obtain ⟨r,hr⟩ := step w (fun _ ↦ rfl)
  obtain ⟨i,hi⟩ := step s (fun _ ↦ rfl)
  obtain ⟨p,hp⟩ := step Trajectory.c (fun _ ↦ rfl)
  obtain ⟨q,hq⟩ := step Trajectory.d (fun _ ↦ rfl)
  refine ⟨⟨r,i,p,q⟩, (sol_map_iff (algebraMap L K)).1 ?_⟩
  rwa [map,hr,hi,hp,hq]

theorem straight [IsAlgClosed K] (hne : c^3 - d^2 ≠ 0)
    {a b : K} (ha : k.c₄ a b = c) (hb : k.c₆ a b = d) :
    ∃ T : Trajectory K, T.Sol k c d ∧ ∃ u v : K[X],
      u.eval 0 = a ∧ v.eval 0 = b ∧ k.c₄ u v = T.c ∧ k.c₆ u v = T.d := by
  subst c d
  let x := k.du a b
  let y := k.dv a b
  let r := ((k.m+1 : K)*k.W a b)⁻¹
  have hr : r*((k.m+1 : K)*k.W a b) = 1 := by
    apply inv_mul_cancel₀
    refine mul_ne_zero (by exact_mod_cast k.m.succ_ne_zero) (fun h ↦ hne ?_)
    rw [k.klein, h, zero_pow k.odd.pos.ne', mul_zero]
  let u := C a + X*C x
  let v := C b + X*C y
  have hu : derivative u = C x := by simp [u]
  have hv : derivative v = C y := by simp [v]
  have hu₀ : u.eval 0 = a := by simp [u]
  have hv₀ : v.eval 0 = b := by simp [v]
  have det : C r*(v*C x - u*C y) = 1 := by
    rw [show v*C x - u*C y = C (b*x-a*y) by simp [u,v]; ring,
      ← C_mul, k.determinant, hr, C_1]
  let w := C r*((k.m+1 : K[X])*k.W u v)
  let s := C r*(C y*k.du u v - C x*k.dv u v)
  let D := w • (derivative' : Derivation K K[X] K[X])
  have dD (p) : D p = w * derivative p := rfl
  have Du : D u = s*u + k.du u v := by
    rw [dD,hu]
    unfold w s
    rw [← k.determinant]
    linear_combination k.du u v * det
  have Dv : D v = s*v + k.dv u v := by
    rw [dD,hv]
    unfold w s
    rw [← k.determinant]
    linear_combination k.dv u v * det
  refine ⟨⟨w,s,k.c₄ u v,k.c₆ u v⟩, ?_, u,v,hu₀,hv₀,rfl,rfl⟩
  constructor
  · exact hne
  · change evalRingHom 0 w = 1
    simpa only [w, _root_.map_mul, _root_.map_add, _root_.map_natCast, _root_.map_one,
      k.map_W, coe_evalRingHom, eval_C, hu₀, hv₀] using hr
  · change evalRingHom 0 s = 0
    simp only [s, _root_.map_mul, _root_.map_sub, k.map_du, k.map_dv,
      coe_evalRingHom, eval_C, hu₀, hv₀, x, y]
    ring
  · simpa only [coe_evalRingHom, hu₀, hv₀] using k.map_c₄ (evalRingHom 0) u v
  · simpa only [coe_evalRingHom, hu₀, hv₀] using k.map_c₆ (evalRingHom 0) u v
  · change derivative w = _ * s
    have hh := k.der_W derivative' u v
    simp only [derivative'_apply, hu, hv] at hh
    simp [w, s, derivative_mul, hh]
    ring
  · change D s = k.m * (s^2 - k.c₄ u v)
    conv_lhs => unfold s
    simp only [D.leibniz, _root_.map_sub, k.der_du D Du Dv, k.der_dv D Du Dv, smul_eq_mul,
      derivation_C, mul_zero, add_zero]
    unfold s
    linear_combination - (k.m : K[X]) * k.c₄ u v * det
  · exact k.der_c₄ D Du Dv
  · exact k.der_c₆ D Du Dv
  · have : C (k.W a b) * w = k.W u v := by
      calc
        _ = C (r * ((k.m+1 : K)*k.W a b)) * k.W u v := by simp [w]; ring
        _ = _ := by rw [hr, C_1, one_mul]
    dsimp only
    rw [k.klein, k.klein, C_mul, C_pow, mul_assoc, ← mul_pow, this, C_eq_natCast]
  · rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed _ K]
    intro t
    by_contra! h
    obtain ⟨(hw : aeval t w = 0),(hc : aeval t (k.c₄ u v) = 0)⟩ := h
    rw [k.map_c₄] at hc
    unfold w at hw
    rw [_root_.map_mul, _root_.map_mul, _root_.map_add, _root_.map_natCast, _root_.map_one,
      aeval_C, Algebra.algebraMap_self_apply, k.map_W] at hw
    have h1 : r ≠ 0 := left_ne_zero_of_mul_eq_one hr
    have h2 : (k.m : K) + 1 ≠ 0 := by exact_mod_cast k.m.succ_ne_zero
    obtain ⟨hu',hv'⟩ := k.common
      (eq_zero_of_ne_zero_of_mul_left_eq_zero h2
        (eq_zero_of_ne_zero_of_mul_left_eq_zero h1 hw)) hc
    simp at hu' hv'
    simpa [hu',hv'] using congrArg (aeval t) det

theorem Sol.lift [IsAlgClosed K] (h : T.Sol k c d) {a b : K}
    (ha : k.c₄ a b = c) (hb : k.c₆ a b = d) :
    ∃ u v : K[X], u.eval 0 = a ∧ v.eval 0 = b ∧ k.c₄ u v = T.c ∧ k.c₆ u v = T.d := by
  obtain ⟨U,g,h₁⟩ := straight h.nonsing ha hb
  rwa [h.unique g]

theorem Sol.nonconstant (h : T.Sol k c d) : derivative T.w ≠ 0 := by
  rw [h.dw]
  have m : (k.m : K[X]) ≠ 0 := by exact_mod_cast k.m_pos.ne'
  have n : (k.n : K[X]) ≠ 0 := by exact_mod_cast k.n_pos.ne'
  refine mul_ne_zero (by exact_mod_cast k.m.succ_ne_zero) (fun e => h.nonsing ?_)
  have c0 : T.c = 0 := by simpa [e,m] using h.ds.symm
  have d0 : T.d = 0 := by simpa [c0,n] using h.dc.symm
  simp [← h.c₀, ← h.d₀, c0, d0]

def disc (T : Trajectory K) : K[X] := T.c^3 - T.d^2

omit [CharZero K] in
theorem map_disc (f : K →+* L) : T.disc.map f = (T.map f).disc := by simp [disc]

namespace Sol

variable (h : T.Sol k c d)
include h

theorem degree_w : 0 < T.w.degree :=
  natDegree_pos_iff_degree_pos.mp <| Nat.pos_of_ne_zero
    (fun hn => h.nonconstant (derivative_eq_zero.mpr hn))

omit [CharZero K] in
theorem w_ne : T.w ≠ 0 := fun hw => by simpa [hw] using h.w₀

omit [CharZero K] in
theorem disc_ne : T.disc ≠ 0 := by
  rw [disc, h.klein]
  exact mul_ne_zero (C_ne_zero.mpr h.nonsing) (pow_ne_zero _ h.w_ne)

omit [CharZero K] in
theorem c_ne {t : K} (hw : T.w.eval t = 0) : T.c.eval t ≠ 0 := by
  intro hc
  simpa [hw,hc] using h.cop.map (evalRingHom t)

theorem simple {t : K} (hw : T.w.eval t = 0) : (derivative T.w).eval t ≠ 0 := by
  rw [h.dw, eval_mul, eval_add, eval_natCast, eval_one]
  refine mul_ne_zero (by exact_mod_cast k.m.succ_ne_zero) (fun hs => ?_)
  have : (k.m : K) ≠ 0 := by exact_mod_cast k.m_pos.ne'
  simpa [hw,hs,h.c_ne hw,this] using congrArg (eval t) h.ds.symm

theorem odd_root {r t : K} {x y : K[X]} (hr : r ≠ 0)
    (e : x^2*y = C r * T.disc)
    (hw : T.w.eval t = 0) : y.eval t = 0 := by
  obtain ⟨l,hl⟩ := k.odd
  rw [disc, h.klein, ← mul_assoc, ← C_mul, hl, pow_succ T.w,
    mul_comm 2 l, pow_mul, sq x, sq (T.w^l)] at e
  have nz : C (r*(c^3-d^2)) ≠ 0 := C_ne_zero.mpr (mul_ne_zero hr h.nonsing)
  have nw := h.w_ne
  have np := pow_ne_zero l nw
  have nh := mul_ne_zero np np
  have nb := mul_ne_zero nh nw
  have na := mul_ne_zero nz nb
  have nx : x*x*y ≠ 0 := e.symm ▸ na
  have cm : rootMultiplicity t (C (r*(c^3-d^2))) = 0 :=
    rootMultiplicity_eq_zero (by rw [IsRoot,eval_C]; exact C_ne_zero.mp nz)
  by_contra bad
  have em := congrArg (rootMultiplicity t) e
  rw [rootMultiplicity_mul nx, rootMultiplicity_mul (left_ne_zero_of_mul nx),
    rootMultiplicity_mul na, rootMultiplicity_mul nb, rootMultiplicity_mul nh,
    cm, rootMultiplicity_eq_zero (p := y) bad] at em
  have lo : 0 < rootMultiplicity t T.w := (rootMultiplicity_pos nw).mpr hw
  have hi : ¬ 1 < rootMultiplicity t T.w :=
    fun a => h.simple hw ((one_lt_rootMultiplicity_iff_isRoot nw).mp a).2
  omega

variable [IsAlgClosed K]

theorem nonsquare {r : K} (hr : r ≠ 0) (x : K[X]) :
    x^2 ≠ C r * T.disc := by
  intro e
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root _ h.degree_w.ne'
  simpa using h.odd_root hr ((mul_one _).trans e) ht

theorem no_cubic (x : K[X]) : x^3 - 3*T.c*x - 2*T.d ≠ 0 := by
  intro eqn
  let f := x^2 - T.c
  have factor : f^2*(4*T.c - x^2) = C 4 * T.disc := by
    rw [disc, C_ofNat]
    unfold f
    linear_combination - (x^3 - 3*T.c*x + 2*T.d) * eqn
  have no (t : K) : ¬ f.IsRoot t := by
    intro ht
    have hw : T.w.eval t = 0 := by
      by_contra hn
      rw [disc,h.klein] at factor
      have := h.nonsing
      simpa [ht.eq_zero, hn, this] using congrArg (eval t) factor.symm
    have z := h.odd_root (by norm_num) factor hw
    apply h.c_ne hw
    simp [f, IsRoot] at ht z
    linear_combination (ht + z)/3
  have fn : f ≠ 0 := fun e => no 0 (by simp [e])
  have df : derivative f = 0 := by
    rw [derivative_eq_zero]
    by_contra e
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_root f
      (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero e)).ne'
    exact no t ht
  have n : (k.n : K[X]) ≠ 0 := by exact_mod_cast k.n_pos.ne'
  have dx : T.w * derivative x = k.n * (T.s*x + x^2 - 2*T.c) := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3 : K[X]) ≠ 0) fn)
    have de := congrArg derivative eqn
    simp [derivative_mul, derivative_pow, C_ofNat] at de
    unfold f
    linear_combination T.w * de + 3*x * h.dc + 2 * h.dd -
      3*(k.n : K[X])*(T.s+x)*eqn
  have ef : (k.n : K[X])*f*(2*T.s+x) = 0 := by
    simp [f, derivative_pow, C_ofNat] at df
    unfold f
    linear_combination T.w * df + h.dc - 2*x * dx - (k.n : K[X])*eqn
  have ex : x = -(2*T.s) :=
    eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp ef).resolve_left (mul_ne_zero n fn))
  have z : 4*T.c - x^2 = 0 := by
    have nz : (k.m : K[X]) + k.n ≠ 0 := by
      exact_mod_cast (add_pos k.m_pos k.n_pos).ne'
    apply mul_left_cancel₀ nz
    rw [ex] at dx ⊢
    simp [derivative_mul] at dx
    linear_combination 2*dx + 4*h.ds
  rw [z, mul_zero] at factor
  exact mul_ne_zero (C_ne_zero.mpr (by norm_num)) h.disc_ne factor.symm

end Sol
end Trajectory
end OAI.NumberTheory.Transcendence.Modularity.Switch
