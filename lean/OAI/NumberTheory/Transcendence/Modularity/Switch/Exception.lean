module

public import OAI.NumberTheory.Transcendence.Modularity.Switch.Intersection
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Two and five

With a point of order 2 and a 5-line we get a parameter on X₀(10).
This will exclude j=0 with this structure over ℚ(√5).
With two distinct 5-lines we obtain modular parametrizations of
our four exceptions.

Here again we work directly on the equations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Switch

variable {K : Type} [Field K]

/-- Relation on z (the 2-parameter with j = (z+16)^3/z) and T (the 10-parameter). -/
def Ten (z T : K) : Prop := z*T = (T-1)^5*(T-5)

/--
Two distinct x-coordinates on v²=u³+Au²+Bu exchanged by duplication.
This encodes the cyclic order-5 subgroup.
-/
structure Cycle (A B x y : K) : Prop where
  ne : x ≠ y
  dbl : (x^2-B)^2 = 4*(x*y)*(x^2+A*x+B)
  dbl' : (y^2-B)^2 = 4*(x*y)*(y^2+A*y+B)

def tenParam (B x y : K) := B / (x*y)

variable {A B x y : K} [CharZero K]

lemma Cycle.nonzero (c : Cycle A B x y) (nz : B ≠ 0) : x*y ≠ 0 := by
  obtain ⟨hne,d,d'⟩ := c
  grobner

lemma Cycle.ten_identities (c : Cycle A B x y) (nz : B ≠ 0) (t : K)
    (ht : t = tenParam B x y) :
    (x+y)^2 = x*y*(t^2 - 2*t + 5) ∧ 4*A = (x+y)*(t^2 - 4*t - 1) := by
  replace ht := (eq_div_iff (c.nonzero nz)).mp ht
  obtain ⟨hne,d,d'⟩ := c
  constructor <;> grobner

theorem Cycle.ten (c : Cycle A B x y) (nz : B ≠ 0) :
    Ten (16*(A^2-4*B)/B) (tenParam B x y) := by
  generalize eq : tenParam B x y = t
  obtain ⟨s,a⟩ := c.ten_identities nz t eq.symm
  have := (eq_div_iff (c.nonzero nz)).mp eq.symm
  unfold Ten
  field_simp
  clear eq c
  grobner

lemma Cycle.ten_inj (c : Cycle A B x y) (a : A ≠ 0) (nz : B ≠ 0)
    {u v} (d : Cycle A B u v) (e : tenParam B x y = tenParam B u v) :
    x = u ∨ x = v := by
  generalize q : tenParam B x y = t at e
  have c₁ := (c.ten_identities nz _ q.symm).2
  have d₁ := (d.ten_identities nz _ e).2
  have c₂ := (eq_div_iff (c.nonzero nz)).mp q.symm
  have d₂ := (eq_div_iff (d.nonzero nz)).mp e
  rw [← sub_eq_zero, ← sub_eq_zero (a := x) (b := v), ← mul_eq_zero]
  clear c d e q
  grobner

/-! ## Excluding j=0 -/

section
open Descent (Five)
open Polynomial

private def sextic : ℤ[X] :=
  X^6 + C 5 * (-2*X^5 + 7*X^4 - 12*X^3 + 11*X^2 - 2*X + 1)

private lemma sextic_monic : sextic.Monic := by
  unfold sextic
  monicity!

private lemma sextic_deg : sextic.natDegree = 6 := by
  unfold sextic
  compute_degree!

private lemma sextic_irr : Irreducible (sextic.map (algebraMap ℤ ℚ)) := by
  apply sextic_monic.irreducible_iff_irreducible_map_fraction_map.mp
  have eis : sextic.IsEisensteinAt (Ideal.span {5}) := by
    constructor
    · rw [sextic_monic.leadingCoeff, Ideal.mem_span_singleton]; decide
    · intro n hn
      rw [sextic_deg] at hn
      rw [sextic, coeff_add, coeff_X_pow, ite_eq_right (by omega), zero_add,
        coeff_C_mul, Ideal.mem_span_singleton]
      exact dvd_mul_right ..
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num [sextic]
  apply eis.irreducible _ sextic_monic.isPrimitive
  · rw [sextic_deg]; decide
  · rw [Ideal.span_singleton_prime (by decide)]
    exact Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)

theorem Ten.ne (F : Five K) (t : K) : ¬ Ten (-16) t := by
  intro h
  have poly := minpoly.eq_of_irreducible_of_monic sextic_irr
    (x := t) (by
      unfold sextic
      simp [map_ofNat]
      unfold Ten at h
      linear_combination -h) (sextic_monic.map _)
  obtain ⟨a,ha⟩ := F.fixed (x := -(t + F.tau t)) (by rw [map_neg,map_add,F.invol,add_comm])
  obtain ⟨b,hb⟩ := F.fixed (x := t * F.tau t) (by rw [map_mul,F.invol,mul_comm])
  let q : ℚ[X] := X^2 + C a * X + C b
  have div : minpoly ℚ t ∣ q := minpoly.dvd _ _ (by simp [q,ha,hb]; ring)
  have dq : q.natDegree = 2 := by unfold q; compute_degree!
  have nq : q ≠ 0 := by intro e; rw [e, natDegree_zero] at dq; contradiction
  have := natDegree_le_of_dvd div nq
  rw [dq, ← poly, sextic_monic.natDegree_map, sextic_deg] at this
  contradiction

end


namespace Exceptional

open Polynomial

variable {x y z t u : K}

private def c {y : K} (h : IsAlgebraic ℚ y) : (algebraicClosure ℚ K)[X] :=
  C ⟨y, mem_algebraicClosure_iff.mpr h⟩

@[local simp]
private lemma evc (h : IsAlgebraic ℚ y) :
    aeval x (c h) = y := by rw [c, aeval_C]; rfl

omit [CharZero K] in
private lemma test {F : Type} [Field F] [Algebra F K] (hx : Transcendental F x) (v : K)
    (P Q : (algebraicClosure F K)[X]) :
    aeval x P = aeval x Q → aeval v P = aeval v Q := by
  intro h
  have : P = Q := by
    rw [← sub_eq_zero]
    by_contra n
    exact hx.extendScalars (algebraicClosure F K)
      ⟨P-Q,n, by rw [map_sub,h,sub_self]⟩
  rw [this]

attribute [local simp] map_ofNat

private lemma nz (hx : Transcendental ℚ x) : x ≠ 0 := by
  simpa using test hx 1 X 0

theorem trans_z {j : K} (hj : Transcendental ℚ j)
    (e : j*z = (z+16)^3) : Transcendental ℚ z := by
  intro a
  have h := test hj (j+1) (X*c a) ((c a + 16)^3)
  simp [e] at h
  grobner

theorem trans_t (hz : Transcendental ℚ z) (e : Ten z t) : Transcendental ℚ t := by
  intro a
  unfold Ten at e
  have h := test hz (z+1) (X*c a) ((c a-1)^5*(c a-5))
  simp [e] at h
  grobner

/-- Intermediate genus-2 curve. -/
def genus (r : K) := r^6+4*r^5+10*r^3+4*r+1

theorem genus_square (et : Ten z (1+t)) {r : K} (eu : Ten z (1+r*t))
    (ne : r ≠ 1) (ht : Transcendental ℚ t) :
    Transcendental ℚ r ∧ IsSquare (genus r) := by
  have nt := nz ht
  have h : (t-4)*(1+r*t) = r^5*(r*t-4)*(1+t) := by
    unfold Ten at *
    apply mul_left_cancel₀ (pow_ne_zero 5 nt)
    linear_combination -(1+r*t)*et + (1+t)*eu
  clear et eu nt
  have hr : Transcendental ℚ r := by
    intro a
    have e := test ht (-1) ((X-4)*(1+c a*X)) (c a^5*(c a*X-4)*(1+X))
    simp [h] at e
    norm_num at e
    exact ne (by grobner)
  have d : (1-r)*(r^2+3*r+1) ≠ 0 := by
    have := test hr 0 ((1-X)*(X^2+3*X+1)) 0
    simpa using this
  refine ⟨hr, ?_⟩
  refine ⟨(2*(r-r^6)*t + 1-4*r-r^6+4*r^5) / ((1-r)*(r^2+3*r+1)), ?_⟩
  unfold genus
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero d d)]
  linear_combination -4*(r-r^6)*h

variable (K) in
def Rich : Prop :=
  ∃ r : K, Transcendental ℚ r ∧ IsSquare (genus r)

theorem rich (hz : Transcendental ℚ z) (et : Ten z t) (eu : Ten z u) (ne : t ≠ u) :
    Rich K := by
  have ht := trans_t hz et
  have htt : Transcendental ℚ (t-1) := by
    intro a
    have h := test ht (t+1) (X-1) (c a)
    simp at h
    grobner
  let r := (u-1)/(t-1)
  have hr : r * (t-1) = u-1 := div_mul_cancel₀ _ (nz htt)
  exact ⟨r, genus_square (z := z)
    (by rwa [show 1+(t-1) = t by ring])
    (by rwa [hr, show 1+(u-1) = u by ring])
    (fun e => ne (by rw [e,one_mul] at hr; simpa using hr))
    htt⟩

theorem rich_of_cycles (h : Transcendental ℚ (16*(A^2-4*B)/B))
    (c : Cycle A B x y) {u v} (d : Cycle A B u v) (n : x ≠ u) (m : x ≠ v) :
    Rich K := by
  have b : B ≠ 0 := by rintro rfl; exact nz h (by simp)
  have a : A ≠ 0 := by
    rintro rfl
    rw [show 16*(0^2-4*B)/B = -64 by field_simp; ring] at h
    have := test h 0 X (-64)
    norm_num at this
  exact rich h (c.ten b) (d.ten b) (fun e => (c.ten_inj a b d e).elim n m)

variable (K) in
def Produces (a b d : K) : Prop :=
  ∃ x y : K, Transcendental ℚ x ∧ y^2 = x^3 + a*x^2 + b*x + d

namespace Rich

variable (h : Rich K)
include h

theorem plus : Produces K (-7) (-32) 256 := by
  obtain ⟨r,hr,w,hw⟩ := h
  have nr : r+1 ≠ 0 := by
    have := test hr 0 (X+1) 0
    simpa using this
  refine ⟨16*r/(r+1)^2, 16*w/(r+1)^3, ?_, ?_⟩
  · intro a
    have := test hr (-1) (c a*(X+1)^2) (16*X)
    norm_num [pow_ne_zero 2 nr] at this
  · unfold genus at hw
    field_simp
    linear_combination -256 * hw

theorem minus : Produces K 25 200 400 := by
  obtain ⟨r,hr,w,hw⟩ := h
  have nr : r-1 ≠ 0 := by
    have := test hr 0 (X-1) 0
    simpa using this
  refine ⟨20*r/(r-1)^2, 20*w/(r-1)^3, ?_, ?_⟩
  · intro a
    have := test hr 1 (c a*(X-1)^2) (20*X)
    norm_num [pow_ne_zero 2 nr] at this
  · unfold genus at hw
    field_simp
    linear_combination -400 * hw

theorem plus' : Produces K (-7) 368 (-1984) := by
  obtain ⟨x,y,hx,e⟩ := h.plus
  have n : x-4 ≠ 0 := by
    have := test hx 0 (X-4) 0
    norm_num at this
    exact this
  refine ⟨(x*(x-4)^2 - 80*(x-4) + 320)/(x-4)^2,
    y*((x-4)^3 + 80*(x-4) - 640)/(x-4)^3, ?_, ?_⟩
  · intro a
    have := test hx 4 (c a*(X-4)^2) (X*(X-4)^2 - 80*(X-4)+320)
    norm_num [pow_ne_zero 2 n] at this
  · field_simp
    rw [e]
    ring

theorem minus' : Produces K 25 (-1800) (-50800) := by
  obtain ⟨x,y,hx,e⟩ := h.minus
  have n := nz hx
  refine ⟨(x^3 + 400*x + 1600)/x^2, y*(x^3 - 400*x - 3200)/x^3, ?_, ?_⟩
  · intro a
    have := test hx 0 (c a*X^2) (X^3 + 400*X + 1600)
    norm_num [pow_ne_zero 2 n] at this
  · field_simp
    rw [e]
    ring

end Rich

/-- A model for a j-invariant, in the parametrized class. -/
def Formula (j : ℚ) : Prop :=
  ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ j * (a^3-b^2) = 1728*a^3 ∧
    ∀ (K : Type) [Field K] [CharZero K], Rich K → Produces K 0 (-3*a) (2*b)

def ca (A B : ℚ) := (A^2/3 - B)/3
def cb (A B D : ℚ) := (D-A*B/3+2*A^3/27)/2

theorem formula {j : ℚ} (A B D : ℚ)
    (na : ca A B ≠ 0) (nb : cb A B D ≠ 0)
    (e : j * (ca A B ^ 3 - cb A B D ^ 2) = 1728 * ca A B ^ 3)
    (h : ∀ (K : Type) [Field K] [CharZero K], Rich K → Produces K A B D) :
    Formula j := by
  refine ⟨_, _, na, nb, e, fun K _ _ g => ?_⟩
  obtain ⟨x,y,hx,eq⟩ := h K g
  let r : ℚ := A/3
  refine ⟨x+r,y, ?_, ?_⟩
  · intro a
    have : IsAlgebraic ℚ (r:K) := isAlgebraic_algebraMap _
    exact hx (by simpa using a.sub this)
  · rw [eq]
    unfold r ca cb
    push_cast
    ring

theorem formula_four {j : ℚ} (h : Four j) : Formula j := by
  rcases h with rfl|rfl|rfl|rfl
  · refine formula 25 200 400 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun K _ _ g => ?_)
    push_cast
    exact g.minus
  · refine formula (-7) (-32) 256 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun K _ _ g => ?_)
    push_cast
    exact g.plus
  · refine formula 25 (-1800) (-50800) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun K _ _ g => ?_)
    push_cast
    exact g.minus'
  · refine formula (-7) 368 (-1984) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun K _ _ g => ?_)
    push_cast
    exact g.plus'

/-- For any curve in the exception list:
over a field with genus-two solution (e.g., function field of the modular curve) and
containing a prescribed quadratic constant, a transcendental point exists. -/
theorem parametrize {a b j : ℚ} (h : Four j) (ha : a ≠ 0) (hb : b ≠ 0)
    (hj : j * (a^3-b^2) = 1728*a^3) :
    ∃ d : ℚ, d ≠ 0 ∧
      ∀ (K : Type) [Field K] [CharZero K], Rich K → IsSquare (d:K) →
        ∃ x y : K, Transcendental ℚ x ∧ y^2 = x^3 - 3*a*x + 2*b := by
  obtain ⟨A,B,nA,nB,e,g⟩ := formula_four h
  let d := b*A/(B*a)
  have nd : d ≠ 0 := div_ne_zero (mul_ne_zero hb nA) (mul_ne_zero nB ha)
  have nj : j ≠ 0 := by rintro rfl; simp [ha] at hj
  have sq : b^2*A^3 = B^2*a^3 := by
    apply mul_left_cancel₀ nj
    linear_combination a^3*e - A^3*hj
  have da : d^2*A = a := by dsimp [d]; field_simp; linear_combination sq
  have db : d^3*B = b := by dsimp [d]; field_simp; linear_combination sq
  refine ⟨d,nd,?_⟩
  rintro K _ _ rich ⟨u,hu⟩
  obtain ⟨x,y,hx,eq⟩ := g K rich
  refine ⟨x*d, y*u^3, ?_, ?_⟩
  · intro alg
    have : IsAlgebraic ℚ ((d⁻¹:ℚ):K) := isAlgebraic_algebraMap _
    exact hx (by simpa [mul_assoc, nd] using IsAlgebraic.mul alg this)
  · rw [mul_pow, eq, ← da, ← db]
    push_cast
    rw [hu]
    ring

end Exceptional

end OAI.NumberTheory.Transcendence.Modularity.Switch
