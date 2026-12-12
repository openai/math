module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Arithmetic for an elementary descent

For the curves y²=x(x-9d)(x-25d), d=1 or 5.

* If x > 25d and v₅(x) even then x, x-9d, x-25d all squares in ℚ.
* A natural number depending only on v₂(x-25d) strictly increases with
  duplication.

Both purely valuation considerations, plus the fact that positive rationals
with all valuations even are squares.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Switch.Descent

local notation "v" => padicValRat

/-! ## Valuations of squares -/

variable {x y z : ℚ}

lemma v_sq (h : IsSquare x) (p : ℕ) [Fact p.Prime] : v p x % 2 = 0 := by
  obtain ⟨_, rfl⟩ := h
  rw [← sq, padicValRat.pow]
  omega

lemma sq_global (hx : 0 < x) (h : ∀ p [Fact p.Prime], v p x % 2 = 0) :
    IsSquare x := by
  let n := x.num.toNat * x.den
  have hd : (x.den : ℚ) ^ 2 ≠ 0 := by positivity
  have he : (n : ℚ) = x * x.den^2 := by
    simp [n, sq, ← mul_assoc, x.mul_den_eq_num]
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr hx).le
  have hn : n ≠ 0 := Nat.cast_ne_zero.mp (he.symm ▸ mul_ne_zero hx.ne' hd)
  rw [← (div_eq_iff hd).mpr he]
  refine (IsSquare.map (Nat.castRingHom ℚ) ?_).div (IsSquare.sq _)
  rw [← Nat.prod_factorization_pow_eq_self hn, Finsupp.prod]
  apply Finset.prod_induction _ _ (fun _ _ => IsSquare.mul) IsSquare.one
  intro p hp
  have pr : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  have : Fact p.Prime := ⟨pr⟩
  refine Even.isSquare_pow ?_ p
  rw [Nat.factorization_def n pr, Nat.even_iff]
  have := padicValRat.of_nat (p := p) (n := n)
  rw [he, padicValRat.mul hx.ne' hd, padicValRat.pow] at this
  specialize h p
  omega

variable {p : ℕ} [Fact p.Prime]

lemma v_other (q : ℕ) [Fact q.Prime] (h : p ≠ q) : v p q = 0 := by
  rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd
    ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).not.mpr h)]
  rfl

/-! ## Leading unit character -/

section
variable (p)

lemma norm_head (hx : x ≠ 0) : ‖(x : ℚ_[p]) / (p : ℚ_[p]) ^ v p x‖ = 1 := by
  rw [norm_div, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hx),
    Padic.valuation_ratCast, norm_zpow, Padic.norm_p, inv_zpow, zpow_neg]
  have := (Fact.out : p.Prime).ne_zero
  exact div_self (inv_ne_zero (zpow_ne_zero _ (Nat.cast_ne_zero.mpr this)))

def head (x : ℚ) : ℤ_[p] :=
  ⟨(x : ℚ_[p]) / (p : ℚ_[p]) ^ v p x, by
    by_cases hx : x = 0
    · simp [hx]
    · exact (norm_head p hx).le⟩

def ac (x : ℚ) : ZMod p := PadicInt.toZMod (head p x)

lemma ac_ne (hx : x ≠ 0) : ac p x ≠ 0 :=
  have : IsUnit (head p x) := PadicInt.isUnit_iff.mpr (norm_head p hx)
  (this.map PadicInt.toZMod).ne_zero

set_option backward.isDefEq.respectTransparency false in
lemma ac_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    ac p (x * y) = ac p x * ac p y := by
  rw [ac, ac, ac, ← map_mul]
  congr 1
  apply PadicInt.ext
  have := (Fact.out : p.Prime).ne_zero
  simp [head, this, padicValRat.mul hx hy, zpow_add₀, div_mul_div_comm]

set_option backward.isDefEq.respectTransparency false in
lemma ac_add (h : v p x ≤ v p y) (e : v p (x + y) = v p x) :
    ac p (x + y) = ac p x + if v p x < v p y then 0 else ac p y := by
  let n := (v p y - v p x).toNat
  have he : v p y = v p x + n := by dsimp [n]; omega
  have pn : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have : head p (x + y) = head p x + head p y * (p : ℤ_[p]) ^ n := by
    apply PadicInt.ext
    simp [head, e, he, zpow_add₀ pn]
    field_simp
  rw [ac, this, map_add, map_mul, map_pow, map_natCast, ZMod.natCast_self]
  rcases h.eq_or_lt with h|h
  · simp [show n = 0 by omega, h, ac]
  · simp [h, zero_pow (show n ≠ 0 by omega), ac]

def chi (x : ℚ) : ℤ := quadraticChar (ZMod p) (ac p x)

lemma chi_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    chi p (x * y) = chi p x * chi p y := by
  simp only [chi, ac_mul p hx hy, map_mul]

lemma chi_sq (hx : x ≠ 0) : chi p x ^ 2 = 1 := quadraticChar_sq_one (ac_ne p hx)

lemma chi_of_sq (hx : x ≠ 0) (h : IsSquare x) : chi p x = 1 := by
  obtain ⟨a,rfl⟩ := h
  have ha := left_ne_zero_of_mul hx
  rw [chi_mul p ha ha, ← sq, chi_sq p ha]

lemma coe_head (x : ℚ) : (head p x : ℚ_[p]) = x / (p : ℚ_[p]) ^ v p x := rfl

lemma chi_int (a : ℤ) (h : v p a = 0) :
    chi p a = quadraticChar (ZMod p) a := by
  have e : head p a = a := PadicInt.ext (by rw [coe_head, h]; simp)
  rw [chi, ac, e, map_intCast]

lemma chi_self : chi p p = 1 := by
  have pr := (Fact.out : p.Prime)
  have e : head p p = 1 := PadicInt.ext
    (by rw [coe_head, padicValRat.self pr.one_lt]; simp [pr.ne_zero])
  rw [chi, ac, e, map_one, map_one]

end

lemma chi_add (hx : x ≠ 0) (hy : y ≠ 0) (hz : x + y ≠ 0)
    (h : v p x < v p y) : chi p (x + y) = chi p x := by
  rw [chi, ac_add p h.le (padicValRat.add_eq_of_lt hz hx hy h),
    ite_eq_left h, add_zero, chi]

/-- Eliminating a prime q from the support of x via χₚ. -/
lemma eliminate (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hq : chi p q = -1) (hx : 0 < x) (hxp : chi p x = 1)
    (hs : ∀ r [Fact r.Prime], r ≠ p → r ≠ q → v r x % 2 = 0) :
    v q x % 2 = 0 := by
  have pp := (Fact.out : p.Prime)
  have qq := (Fact.out : q.Prime)
  have hp : (0:ℚ) < p := Nat.cast_pos.mpr pp.pos
  have hq0 : (0:ℚ) < q := Nat.cast_pos.mpr qq.pos
  by_contra hv
  let y := x * q
  have hy : 0 < y := mul_pos hx hq0
  have hys (r) [Fact r.Prime] (hne : r ≠ p) : v r y % 2 = 0 := by
    rw [padicValRat.mul hx.ne' hq0.ne']
    by_cases e : r = q
    · subst r; rw [padicValRat.self qq.one_lt]; omega
    · rw [v_other q e, add_zero]
      exact hs r hne e
  have chy : chi p y = -1 := by rw [chi_mul p hx.ne' hq0.ne', hxp, hq, one_mul]
  by_cases e : v p y % 2 = 0
  · have : chi p y = 1 := chi_of_sq p hy.ne' (sq_global hy fun r _ => by
      by_cases r = p
      · rwa [‹r = p›]
      · exact hys r ‹_›)
    omega
  · have : IsSquare (y * (p:ℚ)) := sq_global (mul_pos hy hp) fun r _ => by
      rw [padicValRat.mul hy.ne' hp.ne']
      by_cases h : r = p
      · subst r; rw [padicValRat.self pp.one_lt]; omega
      · rw [v_other p h, add_zero]; exact hys r h
    have := chi_of_sq p (mul_pos hy hp).ne' this
    rw [chi_mul p hy.ne' hp.ne', chi_self, mul_one] at this
    omega

/-! ## Some constants -/

lemma v_datum (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    v p q = if p = q then 1 else 0 := by
  split
  · subst p; exact padicValRat.self (Fact.out : q.Prime).one_lt
  · exact v_other q ‹_›

lemma chimin3 : chi 3 (-1) = -1 := by
  rw [show (-1 : ℚ) = ((-1:ℤ) : ℚ) by norm_num,
    chi_int 3 _ (by norm_num), quadraticChar_neg_one_iff_not_isSquare]
  unfold IsSquare
  decide

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩


lemma chi_neg (q : ℕ) [Fact q.Prime] (h : p ≠ q)
    (hq : ¬ ∃ a : ZMod p, ↑q = a*a) : chi p q = -1 := by
  rw [← Int.cast_natCast, chi_int p _ (by rw [Int.cast_natCast, v_other q h]),
    Int.cast_natCast, quadraticChar_neg_one_iff_not_isSquare]
  exact hq

lemma chimin5 : chi 5 (-1) = 1 := by
  rw [show (-1 : ℚ) = ((-1:ℤ) : ℚ) by norm_num,
    chi_int 5 _ (by norm_num), quadraticChar_one_iff_isSquare (by decide)]
  exact ⟨2, by decide⟩

/-! ## Triple constraints -/

structure Triple (d x y z : ℚ) : Prop where
  twist : d = 1 ∨ d = 5
  xp : 0 < x
  yp : 0 < y
  zp : 0 < z
  ye : x + -(9*d) = y
  ze : x + -(25*d) = z
  prod : IsSquare (x*y*z)
  even : v 5 x % 2 = 0

/-- Data of b=a+c when the constant c has valuation t, leading character u. -/
structure Shift (p : ℕ) [Fact p.Prime] (a b : ℚ) (t u : ℤ) : Prop where
  lower : min (v p a) t ≤ v p b
  val : v p a ≠ t → v p b = min (v p a) t
  low : v p a < t → chi p b = chi p a
  high : t < v p a → chi p b = u

lemma shift_square {a b d : ℚ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (q : ℕ) [Fact q.Prime] (n : ℕ)
    (he : a + (-(1:ℚ) * d * ((q:ℚ)^n)^2) = b)
    (p : ℕ) [Fact p.Prime] :
    Shift p a b (v p d + if p = q then 2*(n:ℤ) else 0) (chi p (-1) * chi p d) := by
  subst b
  let r := ((q:ℚ)^n)^2
  have hq : (0:ℚ) < q := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have hr : r ≠ 0 := by unfold r; positivity
  have hn : (-1:ℚ) ≠ 0 := by decide
  have hcd := mul_ne_zero hn hd.ne'
  have hc := mul_ne_zero hcd hr
  have e : v p (-1*d*r) = v p d + if p = q then 2*(n:ℤ) else 0 := by
    rw [padicValRat.mul hcd hr, padicValRat.mul hn hd.ne']
    unfold r
    rw [padicValRat.pow, padicValRat.pow, v_datum p q]
    split <;> simp
  rw [← e]
  refine ⟨padicValRat.min_le_padicValRat_add hb.ne',
    padicValRat.add_eq_min hb.ne' ha.ne' hc, chi_add ha.ne' hc hb.ne', fun h => ?_⟩
  rw [add_comm]
  rw [add_comm] at hb
  rw [chi_add hc ha.ne' hb.ne' h, chi_mul p hcd hr, chi_mul p hn hd.ne',
    chi_of_sq p hr (IsSquare.sq _), mul_one]

namespace Triple
variable {d : ℚ} (T : Triple d x y z) (p)
include T

lemma dp : 0 < d := by rcases T.twist with rfl|rfl <;> norm_num

lemma shifts :
    Shift p x y (v p d + if p = 3 then 2 else 0) (chi p (-1) * chi p d) ∧
    Shift p x z (v p d + if p = 5 then 2 else 0) (chi p (-1) * chi p d) ∧
    Shift p y z (v p d + if p = 2 then 4 else 0) (chi p (-1) * chi p d) := by
  refine ⟨?_, ?_, ?_⟩
  · exact shift_square T.xp T.yp T.dp 3 1 (by rw [← T.ye]; push_cast; ring) p
  · exact shift_square T.xp T.zp T.dp 5 1 (by rw [← T.ze]; push_cast; ring) p
  · exact shift_square T.yp T.zp T.dp 2 2 (by rw [← T.ye, ← T.ze]; push_cast; ring) p

lemma vsum : (v p x + v p y + v p z) % 2 = 0 := by
  rw [← padicValRat.mul T.xp.ne' T.yp.ne',
    ← padicValRat.mul (mul_pos T.xp T.yp).ne' T.zp.ne']
  exact v_sq T.prod p

lemma cprod : chi p x * chi p y = chi p z := by
  have h := chi_of_sq p ((mul_pos (mul_pos T.xp T.yp) T.zp).ne') T.prod
  rw [chi_mul p (mul_pos T.xp T.yp).ne' T.zp.ne', chi_mul p T.xp.ne' T.yp.ne'] at h
  calc
    _ = chi p x * chi p y * chi p z ^ 2 := by rw [chi_sq p T.zp.ne', mul_one]
    _ = _ := by rw [sq, ← mul_assoc, h, one_mul]

lemma twist_v (hp : p ≠ 5) : v p d = 0 := by
  rcases T.twist with rfl|rfl
  · simp
  · simpa using v_other 5 hp

lemma xsupp (hp : p ≠ 5) (hp' : p ≠ 3) : v p x % 2 = 0 := by
  obtain ⟨A,B,-⟩ := T.shifts p
  simp [T.twist_v p hp, hp, hp'] at A B
  have := A.val; have := B.val; have := T.vsum p
  omega

lemma x3 (hd : d = 1) : v 3 x % 2 = 0 := by
  subst d
  obtain ⟨A,B,-⟩ := T.shifts 3
  norm_num [chimin3, chi_of_sq 3 one_ne_zero IsSquare.one] at A B
  by_contra h
  have : v 3 x = 1 := by
    have := A.val; have := B.val; have := T.vsum 3
    omega
  have := T.cprod 3
  rw [A.low (by omega), B.high (by omega), ← sq, chi_sq _ T.xp.ne'] at this
  contradiction

lemma x5 (hd : d = 5) : chi 5 x = 1 := by
  subst d
  obtain ⟨A,B,-⟩ := T.shifts 5
  have cd : chi 5 5 = 1 := by simpa using chi_self 5
  have vd : v 5 5 = 1 := by simpa using v_datum 5 5
  norm_num [chimin5, cd, vd] at A B
  have : v 5 x < 1 ∨ 3 < v 5 x := by
    have := A.val; have := B.val; have := T.vsum 5; have := T.even
    omega
  have e := T.cprod 5
  rcases this with h|h
  · rw [A.low h, B.low (by omega), ← sq, chi_sq _ T.xp.ne'] at e
    exact e.symm
  · rwa [A.high (by omega), B.high h, mul_one] at e

theorem xsq : IsSquare x := by
  refine sq_global T.xp fun p _ => ?_
  rcases eq_or_ne p 5 with rfl|hp
  · exact T.even
  rcases ne_or_eq p 3 with hp'|rfl
  · exact T.xsupp p hp hp'
  rcases T.twist with h|h
  · exact T.x3 h
  · exact eliminate 5 3 (chi_neg _ hp.symm (by decide)) T.xp (T.x5 h) (fun p _ => T.xsupp p)

lemma cyz : chi p y = chi p z := by
  simpa [chi_of_sq p T.xp.ne' T.xsq] using T.cprod p

lemma y5 : chi 5 y = 1 := by
  have cd : chi 5 d = 1 := by
    rcases T.twist with rfl|rfl
    · exact chi_of_sq _ one_ne_zero IsSquare.one
    · simpa using chi_self 5
  obtain ⟨A,B,-⟩ := T.shifts 5
  norm_num [chimin5, cd] at A B
  rcases lt_or_ge (v 5 d) (v 5 x) with h|h
  · exact A.high h
  · rw [T.cyz 5, B.low (by omega), chi_of_sq _ T.xp.ne' T.xsq]

lemma y3 (hd : d = 5) : chi 3 y = 1 := by
  subst d
  have cd : chi 3 5 = -1 := by
    simpa using chi_neg (p := 3) 5 (by decide) (by decide)
  obtain ⟨A,B,-⟩ := T.shifts 3
  norm_num [chimin3, cd] at A B
  rcases lt_or_ge (v 3 5) (v 3 x) with h|h
  · rw [T.cyz 3, B.high h]
  · rw [A.low (by omega), chi_of_sq _ T.xp.ne' T.xsq]

lemma ysupp (hp : p ≠ 2) (hd : v p d = 0) : v p y % 2 = 0 := by
  obtain ⟨A,-,B⟩ := T.shifts p
  simp [hd, hp] at A B
  have := v_sq T.xsq p; have := T.vsum p
  have := A.val; have := A.lower; have := B.val
  omega

theorem ysq : IsSquare y := by
  have c2 : v 2 y % 2 = 0 := eliminate 5 2 (chi_neg _ (by decide) (by decide)) T.yp T.y5
    (fun p _ h5 h2 => T.ysupp p h2 (T.twist_v p h5))
  have away (p) [Fact p.Prime] (h : p ≠ 5) : v p y % 2 = 0 := by
    rcases eq_or_ne p 2 with rfl|hne
    · exact c2
    · exact T.ysupp p hne (T.twist_v p h)
  refine sq_global T.yp fun p _ => ?_
  rcases ne_or_eq p 5 with h|rfl
  · exact away p h
  rcases T.twist with rfl|h
  · exact T.ysupp 5 (by decide) (by simp)
  · exact eliminate 3 5 (chi_neg _ (by decide) (by decide)) T.yp (T.y3 h) (fun p _ _ => away p)

theorem zsq : IsSquare z :=
  sq_global T.zp fun p _ => by
    have := v_sq T.xsq p; have := v_sq T.ysq p; have := T.vsum p
    omega

end Triple

/-! ## Duplication -/

lemma ac2 (hx : x ≠ 0) : ac 2 x = 1 :=
  (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ (ac_ne _ hx)

lemma v_two_sum (hx : x ≠ 0) (hy : y ≠ 0) (hs : x+y ≠ 0)
    (h : v 2 x = v 2 y) : v 2 x < v 2 (x+y) := by
  apply lt_of_le_of_ne (padicValRat.le_padicValRat_add_of_le hs h.le)
  intro e
  have := ac2 hs
  rw [ac_add _ h.le e.symm, h, ite_eq_right (lt_irrefl _), ac2 hx, ac2 hy] at this
  contradiction

def step (m : ℤ) : ℕ :=
  if m = 2 then 0 else if m > 0 then 1 else (2-m).toNat

private lemma step_aux (m n i j k : ℤ)
    (hn : n + 2 + m + i + j = 2*k)
    (hi : min m 4 ≤ i) (hj : min m 0 ≤ j)
    (ei : m ≠ 4 → i = min m 4) (ej : m ≠ 0 → j = min m 0)
    (ek : 2*m ≠ 4 → k = min (2*m) 4) (hk : 2*m = 4 → 2*m < k) :
    step m < step n := by
  have : (m≤0 → n<m) ∧ (0<m → m≠2 → n≤0) ∧ (m=2 → n>2) := by omega
  clear hn hi hj ei ej ek hk
  unfold step
  split_ifs <;> omega

lemma step_dup {a b z' : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (va : v 2 a = 4) (vb : v 2 b = 0)
    (hz : z ≠ 0) (hi : z+a ≠ 0) (hj : z+b ≠ 0) (hz' : z' ≠ 0)
    (dup : z'*4*z*(z+a)*(z+b) = (z^2 + -(a*b))^2) :
    step (v 2 z) < step (v 2 z') := by
  have h4 : (4:ℚ) ≠ 0 := by decide
  have v4 : v 2 4 = 2 := by
    rw [show (4:ℚ) = (↑(2:ℕ))^2 by norm_num, padicValRat.pow, v_datum]
    norm_num
  have h₁ := mul_ne_zero hz' h4
  have h₂ := mul_ne_zero h₁ hz
  have h₃ := mul_ne_zero h₂ hi
  have h₄ := mul_ne_zero h₃ hj
  have hk : z^2 + -(a*b) ≠ 0 := fun e => h₄ (by rw [dup,e]; norm_num)
  have vp : v 2 (z^2) = 2 * v 2 z := by simp
  have vq : v 2 (-(a*b)) = 4 := by rw [padicValRat.neg, padicValRat.mul ha hb, va,vb,add_zero]
  have hp := pow_ne_zero 2 hz
  have hq := neg_ne_zero.mpr (mul_ne_zero ha hb)
  apply step_aux _ _ (v 2 (z+a)) (v 2 (z+b)) (v 2 (z^2 + -(a*b)))
  · simpa only [padicValRat.mul h₃ hj, padicValRat.mul h₂ hi, padicValRat.mul h₁ hz,
      padicValRat.mul hz' h4, v4, padicValRat.pow, Nat.cast_ofNat] using congrArg (v 2) dup
  · rw [← va]; exact padicValRat.min_le_padicValRat_add hi
  · simpa only [vb] using padicValRat.min_le_padicValRat_add (p := 2) hj
  · rw [← va]; exact padicValRat.add_eq_min hi hz ha
  · simpa only [vb] using padicValRat.add_eq_min (p := 2) hj hz hb
  · rw [← vp, ← vq]; exact padicValRat.add_eq_min hk hp hq
  · rw [← vp, ← vq]; exact v_two_sum hp hq hk

end OAI.NumberTheory.Transcendence.Modularity.Switch.Descent
