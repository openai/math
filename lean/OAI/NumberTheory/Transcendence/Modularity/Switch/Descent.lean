module

public import OAI.NumberTheory.Transcendence.Modularity.Switch.DescentNumbers
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.LinearCombination

/-!
# The descent

All points on y²=x(x-9)(x-25) over ℚ(√5) are killed by 8.
By trace/antitrace it suffices that on this curve and its 5-twist all
rational points are killed by 4.

For each of the latter curves, we show that modulo 4-torsion,
every rational point can be halved (elementary descent).
A 2-adic valuation argument finishes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Switch.Descent

open WeierstrassCurve Affine


variable {K : Type} [Field K]

def X {W : Affine K} : W.Point → K
  | .zero => 0
  | .some x _ _ => x

def Y {W : Affine K} : W.Point → K
  | .zero => 0
  | .some _ y _ => y

theorem X_eq {W : Affine K} {P Q : W.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    X P = X Q ↔ P = Q ∨ P = -Q := by
  cases P; · contradiction
  cases Q; · contradiction
  exact Point.X_eq_iff

def C (d : K) : Affine K := ⟨0, -34*d, 0, 225*d^2, 0⟩

abbrev E (d : K) := (C d).Point

variable {d : K} {P Q : E d}

lemma negY_eq (d x y : K) : (C d).negY x y = -y := by simp [negY,C]

lemma X_neg (P : E d) : X (-P) = X P := by cases P <;> rfl
lemma Y_neg (P : E d) : Y (-P) = -Y P := by
  cases P
  · exact (neg_zero).symm
  · exact negY_eq ..

lemma addX_eq (d x z l : K) :
    (C d).addX x z l = l^2 + 34*d - x - z := by simp [addX, C]

lemma equation (d x y : K) :
    (C d).Equation x y ↔ y^2 = x * (x - 9*d) * (x - 25*d) := by
  rw [equation_iff, C]
  ring_nf

lemma eqn (P : E d) : Y P ^ 2 = X P * (X P - 9*d) * (X P - 25*d) := by
  cases P with
  | zero => simp [X,Y]
  | some x y h => exact (equation ..).mp h.1

variable [LinearOrder K] [IsStrictOrderedRing K]

lemma point (hd : 0 < d) (x y : K) (h : y^2 = x * (x - 9*d) * (x - 25*d)) :
    ∃ P : E d, P ≠ 0 ∧ X P = x ∧ Y P = y := by
  have disc : (C d).Δ ≠ 0 := by
    simp only [C, Δ, b₂, b₄, b₆, b₈]
    ring_nf
    positivity
  exact ⟨.some x y ((equation_iff_nonsingular_of_Δ_ne_zero disc).mp ((equation ..).mpr h)),
    Point.some_ne_zero _, rfl, rfl⟩

lemma two_zero (P : E d) : 2 • P = 0 ↔ Y P = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg]
  cases P with
  | zero => exact iff_of_true rfl rfl
  | some x y h => rw [Point.neg_some, Point.some.injEq, negY_eq, Y, and_iff_right rfl]; constructor <;> intro <;> linarith

lemma two_ne (h : 2 • P ≠ 0) : Y P ≠ 0 := mt (two_zero P).mpr h

lemma two_x (P : E d) :
    2 • P = 0 ↔ X P = 0 ∨ X P = 9*d ∨ X P = 25*d := by
  rw [two_zero, ← sq_eq_zero_iff, eqn]
  simp [sub_eq_zero, or_assoc]

lemma nz (h : 2 • P ≠ 0) :
    P ≠ 0 ∧ X P ≠ 0 ∧ X P - 9*d ≠ 0 ∧ X P - 25*d ≠ 0 := by
  refine ⟨fun e => h (by rw [e,smul_zero]), ?_⟩
  simpa [two_x, sub_eq_zero] using h

lemma dup_raw (h : 2 • P ≠ 0) :
    X (2 • P) =
      ((3*X P ^ 2 - 68*d*X P + 225*d^2) / (2*Y P))^2 + 34*d - 2*X P := by
  have := nz h
  cases P with
  | zero => exact (this.1 rfl).elim
  | some x y hp =>
    have hy : y ≠ 0 := two_ne h
    have ne : y ≠ (C d).negY x y := by rw [negY_eq]; intro; exact hy (by linarith)
    rw [two_nsmul, Point.add_self_of_Y_ne ne, X, addX_eq, slope_of_Y_ne rfl ne,
      negY_eq, X, Y]
    unfold C
    ring

lemma dup (h : 2 • P ≠ 0) :
    (X (2 • P) - 25*d) * 4 * Y P ^ 2 = ((X P - 25*d)^2 - (20*d)^2)^2 := by
  rw [dup_raw h]
  have := two_ne h
  field_simp
  rw [eqn]
  ring

lemma dup_bound (h : 2 • P ≠ 0) : 25*d ≤ X (2 • P) := by
  by_contra! e
  exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr e) (by norm_num : (0:K)<4))
    (sq_pos_of_ne_zero (two_ne h))).not_ge (by rw [dup h]; positivity)

/-- 4-torsion list. -/
lemma four (hd : 0 < d) (P : E d) :
    4 • P = 0 ↔ X P = 0 ∨ X P = 9*d ∨ X P = 25*d ∨ X P = 5*d ∨ X P = 45*d := by
  rw [show 4 • P = 2 • 2 • P from mul_smul (2:ℕ) 2 P,
    ← or_assoc (a := X P = 9*d), ← or_assoc, ← two_x]
  by_cases h : 2 • P = 0
  · simp [h]
  have := dup_bound h
  have e : 2 • 2 • P = 0 ↔ X (2 • P) = 25*d := by
    rw [two_x, or_iff_right (by linarith), or_iff_right (by linarith)]
  rw [e, or_iff_right h,
    ← sub_eq_zero, ← mul_eq_zero_iff_right (by norm_num : (4:K) ≠ 0),
    ← mul_eq_zero_iff_right (pow_ne_zero 2 (two_ne h)), dup h,
    sq_eq_zero_iff, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> rintro (eq|eq)
  · right; linarith
  · left; linarith
  · right; linarith
  · left; linarith

omit [IsStrictOrderedRing K] in
lemma chord (hP : P ≠ 0) (hQ : Q ≠ 0) (hne : X P ≠ X Q) :
    X (P + Q) =
      ((Y P - Y Q) / (X P - X Q))^2 + 34*d - X P - X Q := by
  cases P; · contradiction
  cases Q; · contradiction
  simp only [X] at hne
  rw [Point.add_of_X_ne hne, X, addX_eq, slope_of_X_ne hne]
  rfl

lemma chord_sq (hP : P ≠ 0) (hQ : Q ≠ 0) (hne : X P ≠ X Q) :
    IsSquare (X P * X Q * X (P+Q)) := by
  refine ⟨(Y P * X Q - Y Q * X P)/(X P - X Q), ?_⟩
  rw [chord hP hQ hne, ← sq]
  have := sub_ne_zero.mpr hne
  field_simp
  linear_combination
    (X P - X Q) * X Q * eqn P - (X P - X Q) * X P * eqn Q

lemma chord_zero (hP : 2 • P ≠ 0) (hQ : Q ≠ 0) (hx : X Q = 0) (hy : Y Q = 0) :
    X P * X (P+Q) = (15*d)^2 := by
  obtain ⟨hp,h,-⟩ := nz hP
  rw [chord hp hQ (by rwa [hx]), hx, hy]
  simp only [sub_zero]
  field_simp
  rw [eqn]
  ring

lemma half (hd : 0 < d) (hP : P ≠ 0)
    (hx : IsSquare (X P)) (hy : IsSquare (X P - 9*d)) (hz : IsSquare (X P - 25*d)) :
    ∃ R, P = 2 • R := by
  obtain ⟨r,hr⟩ := hx
  obtain ⟨s,hs⟩ := hy
  obtain ⟨t,ht⟩ := hz
  let x := (r+s)*(r+t)
  let y := x * (s+t)
  have rs : r+s ≠ 0 := by intro h; rw [eq_neg_of_add_eq_zero_left h] at hr; linarith
  have rt : r+t ≠ 0 := by intro h; rw [eq_neg_of_add_eq_zero_left h] at hr; linarith
  have st : s+t ≠ 0 := by intro h; rw [eq_neg_of_add_eq_zero_left h] at hs; linarith
  have ny : y ≠ 0 := mul_ne_zero (mul_ne_zero rs rt) st
  have b : x - 9*d = (r+s)*(s+t) := by unfold x; linarith
  have c : x - 25*d = (r+t)*(s+t) := by unfold x; linarith
  obtain ⟨R,_,hX,hY⟩ := point hd x y (by rw [b,c]; unfold y x; ring)
  have a : (20*d)^2 = ((r+t)*(r-t))*((s+t)*(s-t)) := by
    rw [show (r+t)*(r-t) = 25*d by linarith, show (s+t)*(s-t) = 16*d by linarith]
    ring
  have e : (x-25*d)^2 - (20*d)^2 = 2*t*y := by
    rw [c,a]
    unfold y x
    ring
  have ne : 2 • R ≠ 0 := by rwa [Ne, two_zero, hY]
  have dd := dup ne
  rw [hX,hY,e] at dd
  have eq : X P = X (2 • R) := by
    suffices X P - 25*d = X (2 • R) - 25*d by linarith only [this]
    rw [ht]
    apply mul_right_cancel₀ (by norm_num : (4:K) ≠ 0)
    apply mul_right_cancel₀ (pow_ne_zero 2 ny)
    rw [dd]
    ring
  rcases (X_eq hP ne).mp eq with h|h
  · exact ⟨R,h⟩
  · exact ⟨-R, by rwa [smul_neg]⟩

lemma components (hd : 0 < d) (h : 2 • P ≠ 0) :
    25*d < X P ∨ 0 < X P ∧ X P < 9*d := by
  have pos : 0 < X P * (X P - 9*d) * (X P - 25*d) :=
    eqn P ▸ sq_pos_of_ne_zero (two_ne h)
  rcases mul_pos_iff.mp pos with h|h
  · exact Or.inl (sub_pos.mp h.2)
  · rcases mul_neg_iff.mp h.1 with h|h
    · right; exact ⟨h.1, sub_neg.mp h.2⟩
    · linarith

omit [IsStrictOrderedRing K] in
lemma ne_two_of_ne_four (h : 4 • P ≠ 0) : 2 • P ≠ 0 :=
  fun e => h ((mul_smul (2:ℕ) 2 P).trans (by rw [e,smul_zero]))

section Rational
variable {d : ℚ}
local notation "v" => padicValRat
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

lemma toggle (h : d = 1 ∨ d = 5) :
    ∃ Q : E d, 4 • Q = 0 ∧ Q ≠ 0 ∧ X Q ≠ 0 ∧ v 5 (X Q) % 2 = 1 := by
  have v5 : v 5 5 = 1 := by simpa using v_datum 5 5
  rcases h with rfl|rfl
  · obtain ⟨Q,hq,hx,_⟩ := point (show (0:ℚ)<1 by decide) 5 20 (by norm_num)
    exact ⟨Q, (four (by decide) Q).mpr (by norm_num [hx]), hq, by rw [hx]; decide,
      by rw [hx,v5]; decide⟩
  · obtain ⟨Q,hq,hx,_⟩ := point (show (0:ℚ)<5 by decide) (5^3) 0 (by norm_num)
    exact ⟨Q, (four (by decide) Q).mpr (by norm_num [hx]), hq, by rw [hx]; decide,
      by rw [hx,padicValRat.pow,v5]; decide⟩

variable (P : E d)

lemma arrange_even (h : d = 1 ∨ d = 5) (hP : 4 • P ≠ 0) :
    ∃ R, 4 • P = 4 • R ∧ v 5 (X R) % 2 = 0 := by
  by_cases e : v 5 (X P) % 2 = 0
  · exact ⟨P,rfl,e⟩
  obtain ⟨Q,hQ,hq,hx,hv⟩ := toggle h
  have eq : 4 • P = 4 • (P+Q) := by rw [smul_add,hQ,add_zero]
  obtain ⟨hp, hp', -⟩ := nz (ne_two_of_ne_four hP)
  have ne : X P ≠ X Q := by
    rw [Ne,X_eq hp hq]
    rintro (e|e)
    · exact hP (e.symm ▸ hQ)
    · exact hP (by rw [e,smul_neg,hQ,neg_zero])
  have := v_sq (chord_sq hp hq ne) 5
  have hxx := (nz (ne_two_of_ne_four (eq ▸ hP))).2.1
  rw [padicValRat.mul (mul_ne_zero hp' hx) hxx, padicValRat.mul hp' hx] at this
  exact ⟨_, eq, by omega⟩

lemma arrange (hd : 0 < d) (hP : 4 • P ≠ 0) (e : v 5 (X P) % 2 = 0) :
    ∃ R, 4 • P = 4 • R ∧ 25*d < X R ∧ v 5 (X R) % 2 = 0 := by
  have h2 := ne_two_of_ne_four hP
  rcases components hd h2 with h|⟨pos,h⟩
  · exact ⟨P,rfl,h,e⟩
  obtain ⟨Q,hq,hx,hy⟩ := point hd 0 0 (by ring)
  have hQ : 4 • Q = 0 := (four hd Q).mpr (.inl hx)
  have c := chord_zero h2 hq hx hy
  have l : 25*d < X (P+Q) := by
    apply lt_of_mul_lt_mul_left _ pos.le
    rw [c]
    nlinarith
  refine ⟨P+Q, by rw [smul_add,hQ,add_zero], l, ?_⟩
  have := v_sq (x := X P * X (P+Q)) (by rw [c]; exact IsSquare.sq _) 5
  rw [padicValRat.mul pos.ne' (by linarith)] at this
  omega

lemma descend (h : d = 1 ∨ d = 5) (hP : 4 • P ≠ 0) :
    ∃ R : E d, 2 • 4 • R = 4 • P := by
  have hd : 0 < d := by rcases h with rfl|rfl <;> decide
  obtain ⟨Q,eq,e⟩ := arrange_even P h hP
  obtain ⟨S,f,l,v5⟩ := arrange Q hd (eq ▸ hP) e
  have t : Triple d (X S) (X S - 9*d) (X S - 25*d) :=
    ⟨h, by linarith, by linarith, sub_pos.mpr l, by ring, by ring,
      by rw [← eqn]; exact IsSquare.sq _, v5⟩
  have n : S ≠ 0 := fun hs => hP (by rw [eq,f,hs,smul_zero])
  obtain ⟨R,hr⟩ := half hd n t.xsq t.ysq t.zsq
  exact ⟨R, by rw [eq,f,hr,smul_comm]⟩

def weight (P : E d) : ℕ := step (v 2 (X P - 25*d))

lemma weight_lt (h : d = 1 ∨ d = 5) (hP : 2 • 2 • P ≠ 0) :
    weight P < weight (2 • P) := by
  have hd : 0 < d := by rcases h with rfl|rfl <;> decide
  have vd : v 2 d = 0 := by
    rcases h with rfl|rfl
    · simp
    · simpa using v_datum 2 5
  have h2 : 2 • P ≠ 0 := fun e => hP (by rw [e,smul_zero])
  have a : X P - 25*d + 16*d = X P - 9*d := by ring
  refine step_dup (a := 16*d) (b := 25*d) (by positivity) (by positivity)
    ?_ ?_ (nz h2).2.2.2 (by rw [a]; exact (nz h2).2.2.1)
    (by rw [sub_add_cancel]; exact (nz h2).2.1) (nz hP).2.2.2 ?_
  · rw [padicValRat.mul (by decide) hd.ne', show (16:ℚ) = (↑(2:ℕ))^4 by decide,
      padicValRat.pow, v_datum, vd]; decide
  · rw [padicValRat.mul (by decide) hd.ne', show (25:ℚ) = (↑(5:ℕ))^2 by decide,
      padicValRat.pow, v_datum, vd]; decide
  · rw [a,sub_add_cancel, show (16*d)*(25*d)=(20*d)^2 by ring,
      ← sub_eq_add_neg, ← dup h2, eqn]
    ring

theorem four_rat (h : d = 1 ∨ d = 5) : 4 • P = 0 := by
  suffices step : ∀ Q : E d, 2 • 4 • Q = 0 by
    by_contra hn
    obtain ⟨R,e⟩ := descend P h hn
    exact hn (e ▸ step R)
  intro Q
  induction hn : weight (4 • Q) using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    by_contra hQ
    obtain ⟨R,e⟩ := descend Q h (fun eq => hQ (by rw [eq,smul_zero]))
    have w := weight_lt (4 • R) h (by rwa [e])
    rw [e,hn] at w
    exact hQ (by rw [← e, ih _ w R rfl, smul_zero])

theorem list_rat (h : d = 1 ∨ d = 5) {x y : ℚ}
    (e : y^2 = x * (x-9*d) * (x-25*d)) :
    x = 0 ∨ x = 9*d ∨ x = 25*d ∨ x = 5*d ∨ x = 45*d := by
  have hd : 0 < d := by rcases h with rfl|rfl <;> decide
  obtain ⟨Q,_,rfl,_⟩ := point hd x y e
  exact (four hd Q).mp (four_rat Q h)

end Rational

/-! ## Quadratic field -/

/-- Data of ℚ(√5). -/
structure Five (K : Type) [Field K] [CharZero K] where
  tau : K →ₐ[ℚ] K
  s : K
  sq : s^2 = 5
  neg : tau s = -s
  invol : Function.Involutive tau
  fixed {x : K} : tau x = x → ∃ q : ℚ, ↑q = x

variable (k : Five K)

/-- Rational points on twist give the 4-torsion bound. -/
theorem Five.four (P : E (1:K)) (r : ℚ) (hr : r = 1 ∨ r = 5)
    (b : K) (sq : b^2 = r)
    (hx : k.tau (X P) = X P) (hy : k.tau (b * Y P) = b * Y P) :
    4 • P = 0 := by
  obtain ⟨x,hx⟩ := k.fixed hx
  obtain ⟨y,hy⟩ := k.fixed hy
  have e : (r*y)^2 = (x*r)*((x*r)-9*r)*((x*r)-25*r) := by
    apply Rat.cast_injective (α := K)
    push_cast
    rw [hx,hy, mul_pow, mul_pow, sq, eqn]
    ring
  have nr : r ≠ 0 := by rcases hr with rfl|rfl <;> decide
  have h := list_rat hr e
  simp [nr] at h
  rw [Descent.four one_pos, ← hx]
  simp only [mul_one]
  exact_mod_cast h

include k

theorem Five.conj_points :
    ∃ g : E (1:K) →+ E (1:K), Function.Involutive g ∧
      (∀ P, k.tau (X P) = X (g P)) ∧
      (∀ P, k.tau (Y P) = Y (g P)) := by
  have e : C (1:K) = (C (1:ℚ)).baseChange K := by ext <;> simp [C]
  unfold E
  rw [e]
  refine ⟨Point.map k.tau, ?_, ?_, ?_⟩
  · intro P
    cases P
    · rfl
    · rw [Point.map_some,Point.map_some]
      exact Point.some.injEq .. |>.mpr ⟨k.invol _, k.invol _⟩
  · intro P
    cases P
    · exact map_zero _
    · rfl
  · intro P
    cases P
    · exact map_zero _
    · rfl

theorem Five.eight (P : E (1:K)) : 4 • 2 • P = 0 := by
  obtain ⟨g,i,x,y⟩ := k.conj_points
  have a : g (P+g P) = P+g P := by rw [map_add,i,add_comm]
  have b : g (P-g P) = -(P-g P) := by rw [map_sub,i,neg_sub]
  rw [show 2 • P = (P+g P)+(P-g P) by abel, smul_add]
  exact add_eq_zero_iff_eq_neg.mpr (by
    rw [k.four (P+g P) 1 (.inl rfl) 1 (by simp) (by rw [x,a]) (by rw [one_mul,y,a]),
      k.four (P-g P) 5 (.inr rfl) k.s (by rw [k.sq]; simp) (by rw [x,b,X_neg])
        (by rw [map_mul,k.neg,y,b,Y_neg,neg_mul_neg]), neg_zero])

/-- Final list, given as rational possibilities and quadratic factors. -/
theorem Five.list {x : K} (h : IsSquare (x * (x-9) * (x-25))) :
    x = 0 ∨ x = 9 ∨ x = 25 ∨ x = 5 ∨ x = 45 ∨
      x^2 - 30*x + 45 = 0 ∨ x^2 - 150*x + 1125 = 0 := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨P,_,rfl,_⟩ := point one_pos x y (by simpa [pow_two] using hy.symm)
  by_cases e : 4 • P = 0
  · have := (Descent.four one_pos P).mp e
    simp only [mul_one] at this
    tauto
  right; right; right; right; right
  have h := ne_two_of_ne_four e
  have l := dup_bound h
  have n : 2 • 2 • P ≠ 0 := by rwa [← mul_smul]
  have dbl : X (2 • P) = 45 := by
    rw [Ne,two_x] at n
    have := (Descent.four one_pos _).mp (k.eight P)
    have : X (2 • P) = 5*1 ∨ X (2 • P) = 45*1 := by tauto
    rcases this with h|h <;> linarith
  have := dup h
  rw [eqn,dbl] at this
  rw [← mul_eq_zero]
  linear_combination -this

end OAI.NumberTheory.Transcendence.Modularity.Switch.Descent
