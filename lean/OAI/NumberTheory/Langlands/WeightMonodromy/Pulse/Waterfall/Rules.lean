module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Power

/-!
# Waterfall rules

For finite pulse estimates. See the tactic file for an overview.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Waterfall

/-! ## Sparse Laurent polynomial rules

Normal form: rational scalar (denominator parameter represents
the *predecessor* of the denominator), or cons a monomial in the
last variable onto smaller terms. -/

def rat (n : ℤ) (d : ℕ) : ℝ := n / (d+1)
def node (x : ℝ) (i : ℤ) (a r : ℝ) := x^i*a + r

local notation "Z" => rat 0 0
local notation "U" => rat 1 0

lemma rat_zero : Z = 0 := by simp [rat]
lemma rat_one : U = 1 := by simp [rat]

lemma rat_add (n : ℤ) (d : ℕ) (m : ℤ) (e : ℕ) (l : ℤ) (f : ℕ)
    (h : (n*(e+1:ℤ) + (d+1:ℤ)*m)*(f+1:ℤ) = l*((d+1:ℤ)*(e+1:ℤ))) :
    rat n d + rat m e = rat l f := by
  unfold rat
  have ne (a : ℕ) : (a:ℝ)+1 ≠ 0 := (add_pos_of_nonneg_of_pos (Nat.cast_nonneg a) one_pos).ne'
  rw [div_add_div _ _ (ne _) (ne _), div_eq_div_iff (mul_ne_zero (ne _) (ne _)) (ne _)]
  exact_mod_cast h

lemma rat_mul (n : ℤ) (d : ℕ) (m : ℤ) (e : ℕ) (l : ℤ) (f : ℕ)
    (h : n*m*(f+1:ℤ) = l*((d+1:ℤ)*(e+1:ℤ))) :
    rat n d * rat m e = rat l f := by
  unfold rat
  have ne (a : ℕ) : (a:ℝ)+1 ≠ 0 := (add_pos_of_nonneg_of_pos (Nat.cast_nonneg a) one_pos).ne'
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (ne _) (ne _)) (ne _)]
  exact_mod_cast h

lemma add_Z (p : ℝ) : p + Z = p := by rw [rat_zero, add_zero]
lemma Z_add (p : ℝ) : Z + p = p := by rw [rat_zero, zero_add]
lemma mul_Z (p : ℝ) : p * Z = Z := by rw [rat_zero, mul_zero]
lemma Z_mul (p : ℝ) : Z * p = Z := by rw [rat_zero, zero_mul]
lemma mul_U (p : ℝ) : p * U = p := by rw [rat_one, mul_one]
lemma U_mul (p : ℝ) : U * p = p := by rw [rat_one, one_mul]

lemma add_swap (p q r : ℝ) (h : q+p = r) : p+q = r := by rw [add_comm]; exact h
lemma mul_swap (p q r : ℝ) (h : q*p = r) : p*q = r := by rw [mul_comm]; exact h

lemma node_zero (x : ℝ) (i : ℤ) (r : ℝ) : node x i Z r = r := by simp [node, rat_zero]
lemma node_single (x a : ℝ) : node x 0 a Z = a := by simp [node, rat_zero]

lemma add_hi (x : ℝ) (i : ℤ) (a r p q t u : ℝ)
    (hp : node x i a r = p) (ht : r+q = t) (hu : node x i a t = u) : p+q = u := by
  rw [←hp, ←hu, node, node, add_assoc, ht]

lemma add_eq (x : ℝ) (i : ℤ) (a r p b s q c t u : ℝ)
    (hp : node x i a r = p) (hq : node x i b s = q)
    (hc : a+b = c) (ht : r+s = t) (hu : node x i c t = u) : p+q = u := by
  rw [← hp, ← hq, ← hu, ← hc, ← ht, node, node, node, mul_add, add_add_add_comm]

lemma mul_hi (x : ℝ) (i : ℤ) (a r q b s : ℝ) (hb : a*q = b) (hs : r*q = s) :
    node x i a r * q = node x i b s := by
  rw [node, node, add_mul, mul_assoc, hb, hs]

def Scale (x : ℝ) (i : ℤ) (a q t : ℝ) : Prop := x^i * a * q = t

lemma mul_same (x : ℝ) (i : ℤ) (a r q t s u : ℝ)
    (ht : Scale x i a q t) (hs : r*q = s) (hu : t+s = u) :
    node x i a r * q = u := by
  unfold Scale at ht
  rw [node, add_mul, hs, ht, hu]

def Fuse (x : ℝ) (i j k : ℤ) : Prop := x^i * x^j = x^k

lemma fuse_pos (x : ℝ) (i j k : ℤ) (hx : 0 < x) (h : i+j=k) : Fuse x i j k :=
  h ▸ (zpow_add₀ hx.ne' i j).symm

lemma fuse_nat (x : ℝ) (i j k : ℤ) (hi : decide (0 ≤ i)) (hj : decide (0 ≤ j))
    (h : i+j=k) : Fuse x i j k := by
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (of_decide_eq_true hi)
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (of_decide_eq_true hj)
  subst k
  rw [Fuse, ← Int.natCast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]

lemma scale_zero (x : ℝ) (i : ℤ) (a : ℝ) : Scale x i a Z Z := mul_Z _

lemma scale_cons (x : ℝ) (i : ℤ) (a : ℝ) (j k : ℤ) (b r q c s t : ℝ)
    (hq : node x j b r = q) (hk : Fuse x i j k)
    (hc : a*b = c) (hs : Scale x i a r s) (ht : node x k c s = t) :
    Scale x i a q t := by
  unfold Scale at *
  unfold Fuse at hk
  rw [← hq, ← ht, node, node, mul_add, mul_mul_mul_comm, hk, hc, hs]

lemma inv_Z : Z⁻¹ = Z := by rw [rat_zero, inv_zero]
lemma inv_from (p q : ℝ) (h : p*q = U) : p⁻¹ = q :=
  inv_eq_of_mul_eq_one_right (h.trans rat_one)

lemma inv_node (x : ℝ) (i j : ℤ) (a b : ℝ) (hj : -i=j) (hb : a⁻¹ = b) :
    (node x i a Z)⁻¹ = node x j b Z := by
  rw [node, node, add_Z, add_Z, mul_inv, ← hj, zpow_neg, hb]

lemma pow_trivial (p : ℝ) : p^0 = U := by rw [pow_zero, rat_one]
lemma pow_self (p : ℝ) : p^1 = p := pow_one p
lemma pow_U (n : ℕ) : U^n = U := by rw [rat_one, one_pow]

lemma pow_step (p : ℝ) (i j k : ℕ) (q r s : ℝ)
    (hk : i+j=k) (hq : p^i = q) (hr : p^j = r) (hs : q*r = s) : p^k = s := by
  rw [← hk, pow_add, hq, hr, hs]

lemma pow_node (x : ℝ) (i : ℤ) (a : ℝ) (n : ℕ) (j : ℤ) (b : ℝ)
    (hj : i*n=j) (hb : a^n = b) :
    (node x i a Z)^n = node x j b Z := by
  rw [node, node, add_Z, add_Z, mul_pow, ← hj, zpow_mul, zpow_natCast, hb]

/-! ## Sign certificates

Blue (`true`) for nonnegative, red (`false`) for nonpositive,
with strictness flag.
-/

def color (d : Bool) (x : ℝ) : ℝ := if d then x else -x

def Tint (d s : Bool) (x : ℝ) : Prop :=
  0 ≤ color d x ∧ (s → 0 < color d x)

lemma Tint.mono {d s : Bool} {x y : ℝ} (h : Tint d s x)
    (g : color d x ≤ color d y) : Tint d s y :=
  ⟨h.1.trans g, fun hs => (h.2 hs).trans_le g⟩

lemma dull (d : Bool) (x : ℝ) (h : Tint d true x) : Tint d false x :=
  ⟨h.1, by simp⟩

lemma tint_zero (d : Bool) : Tint d false Z := by simp [Tint, color, rat_zero]

lemma tint_pos (n : ℤ) (d : ℕ) (h : decide (0 < n)) : Tint true true (rat n d) := by
  have g := div_pos (Int.cast_pos (R := ℝ) |>.mpr (of_decide_eq_true h))
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg d) one_pos)
  exact ⟨g.le, fun _ => g⟩

lemma tint_neg (n : ℤ) (d : ℕ) (h : decide (n < 0)) : Tint false true (rat n d) := by
  have g := neg_pos.mpr (div_neg_of_neg_of_pos
    (Int.cast_lt_zero (R := ℝ) |>.mpr (of_decide_eq_true h))
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg d) one_pos))
  exact ⟨g.le, fun _ => g⟩

lemma tint_node_pos (d s : Bool) (x : ℝ) (i : ℤ) (a : ℝ)
    (hx : 0 < x) (ha : Tint d s a) : Tint d s (node x i a Z) := by
  rw [node, add_Z, Tint,
    show color d (x ^ i * a) = x ^ i * color d a by cases d <;> simp [color]]
  have hp := zpow_pos hx i
  exact ⟨mul_nonneg hp.le ha.1, fun hs => mul_pos hp (ha.2 hs)⟩

lemma tint_node (d s : Bool) (x : ℝ) (i : ℤ) (a : ℝ)
    (hx : 0 ≤ x) (ha : Tint d s a) : Tint d false (node x i a Z) := by
  rw [node, add_Z, Tint,
    show color d (x ^ i * a) = x ^ i * color d a by cases d <;> simp [color]]
  exact ⟨mul_nonneg (zpow_nonneg hx _) ha.1, by simp⟩

/-! ### Horner reduction

In `node x i a r`, insert a substitution y for x^n (writing
i = j+n). Use monotonicity according to the leading coefficient's
sign. If this sign is unknown, use both substitutions.
-/

def Aim (d s : Bool) (x : ℝ) (j : ℤ) (a r y : ℝ) : Prop :=
  Tint d s (x^j*(y*a) + r)

lemma test (d s : Bool) (x : ℝ) (j : ℤ) (a r y c p q : ℝ)
    (hc : y*a = c) (hp : node x j c Z = p) (hq : p+r = q)
    (ht : Tint d s q) : Aim d s x j a r y := by
  rw [node, add_Z] at hp
  rw [Aim, hc, hp, hq]
  exact ht

def Center (d s : Bool) (x : ℝ) (j : ℤ) (a r : ℝ) (n : ℕ) : Prop :=
  0 ≤ x^j → Aim d s x j a r (x^n)

private lemma center (d s : Bool) (x : ℝ) (j : ℤ) (a r : ℝ) (n : ℕ) (y : ℝ)
    (h : y * color d a ≤ x^n * color d a)
    (ht : Aim d s x j a r y) : Center d s x j a r n := by
  intro hx
  apply Tint.mono ht
  have eq (v) : color d (x^j * (v*a) + r) = x^j * (v * color d a) + color d r := by
    cases d <;> simp [color]; exact add_comm ..
  rw [eq, eq]
  exact add_le_add_left (mul_le_mul_of_nonneg_left h hx) _

def Lower (x : ℝ) (n : ℕ) (y : ℝ) := y ≤ x^n
def Upper (x : ℝ) (n : ℕ) (y : ℝ) := x^n ≤ y

lemma via_lower (d s : Bool) (x : ℝ) (j : ℤ) (a r : ℝ) (n : ℕ) (y : ℝ) (t : Bool)
    (hc : Tint d t a) (hy : Lower x n y)
    (ht : Aim d s x j a r y) : Center d s x j a r n :=
  center _ _ _ _ _ _ _ _ (mul_le_mul_of_nonneg_right hy hc.1) ht

lemma via_upper (d s : Bool) (x : ℝ) (j : ℤ) (a r : ℝ) (n : ℕ) (y : ℝ) (t : Bool)
    (hc : Tint (!d) t a) (hy : Upper x n y)
    (ht : Aim d s x j a r y) : Center d s x j a r n := by
  have ha : color d a ≤ 0 := by
    have h := hc.1
    cases d <;> simpa [color] using h
  exact center _ _ _ _ _ _ _ _ (mul_le_mul_of_nonpos_right hy ha) ht

lemma via_both (d s : Bool) (x : ℝ) (j : ℤ) (a r : ℝ) (n : ℕ) (l u : ℝ)
    (hl : Lower x n l) (hu : Upper x n u)
    (hl' : Aim d s x j a r l) (hu' : Aim d s x j a r u) :
    Center d s x j a r n := by
  rcases le_total 0 (color d a) with h | h
  · exact center _ _ _ _ _ _ _ _ (mul_le_mul_of_nonneg_right hl h) hl'
  · exact center _ _ _ _ _ _ _ _ (mul_le_mul_of_nonpos_right hu h) hu'

def Cut (x : ℝ) (i j : ℤ) (n : ℕ) : Prop :=
  0 ≤ x^j ∧ x^j * x^n = x^i

lemma tint_horner (d s : Bool) (x : ℝ) (i j : ℤ) (a r : ℝ) (n : ℕ)
    (hx : Cut x i j n) (h : Center d s x j a r n) :
    Tint d s (node x i a r) := by
  rw [node, ← hx.2, mul_assoc]
  exact h hx.1

lemma cut_affine (x : ℝ) (i : ℤ) (n : ℕ) (h : (n:ℤ)=i) : Cut x i 0 n := by
  rw [← h]
  simp [Cut]

lemma cut_pos (x : ℝ) (i j : ℤ) (n : ℕ) (hx : 0 < x) (h : j+n=i) : Cut x i j n := by
  rw [Cut, ← h, zpow_add₀ hx.ne', zpow_natCast]
  exact ⟨zpow_nonneg hx.le _, rfl⟩

lemma cut_nat (x : ℝ) (i j : ℤ) (n : ℕ) (hx : 0 ≤ x) (hj : decide (0 ≤ j)) (h : j+n=i) :
    Cut x i j n := by
  have f := fuse_nat x _ _ _ hj (decide_eq_true (Int.natCast_nonneg n)) h
  rw [Fuse, zpow_natCast] at f
  exact ⟨zpow_nonneg hx _, f⟩

lemma lower_one (x y : ℝ) (h : y ≤ x) : Lower x 1 y := by simpa [Lower] using h
lemma upper_one (x y : ℝ) (h : x ≤ y) : Upper x 1 y := by simpa [Upper] using h
lemma lower_zero (x : ℝ) (n : ℕ) (hx : 0 ≤ x) : Lower x n Z :=
  rat_zero.symm ▸ (show Lower x n 0 from pow_nonneg hx _)

lemma lower_pow (x : ℝ) (n : ℕ) (y z : ℝ) (h : y ≤ x) (hy : 0 ≤ y) (hz : y^n = z) :
    Lower x n z :=
  hz ▸ (show Lower x n (y^n) from pow_le_pow_left₀ hy h _)

lemma upper_pow (x : ℝ) (n : ℕ) (y z : ℝ) (h : x ≤ y) (hx : 0 ≤ x) (hz : y^n = z) :
    Upper x n z :=
  hz ▸ (show Upper x n (y^n) from pow_le_pow_left₀ hx h _)

lemma lower_cap (x : ℝ) (n k : ℕ) (y z : ℝ) (h : y ≤ x) (hy : 1 ≤ y) (hk : decide (k ≤ n))
    (hz : y^k = z) : Lower x n z := by
  rw [Lower, ← hz]
  exact (pow_le_pow_right₀ hy (of_decide_eq_true hk)).trans
    (pow_le_pow_left₀ (zero_le_one.trans hy) h _)

lemma rat_one_le (n : ℤ) (d : ℕ) (h : decide ((d:ℤ)+1 ≤ n)) : 1 ≤ rat n d := by
  rw [rat, le_div_iff₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos), one_mul]
  exact_mod_cast (of_decide_eq_true h)

/-! ## Frontend -/

lemma read_atom (x : ℝ) : x = node x 1 U Z := by rw [node, add_Z, mul_U, zpow_one]
lemma read_zero : 0 = Z := rat_zero.symm
lemma read_one : 1 = U := rat_one.symm
lemma read_nat (n : ℕ) (i : ℤ) (h : (n:ℤ) = i) : (n:ℝ) = rat i 0 := by rw [← h]; simp [rat]

lemma read_add (a b p q r : ℝ) (ha : a = p) (hb : b = q) (hr : p+q = r) :
    a+b = r := by rw [ha, hb, hr]
lemma read_mul (a b p q r : ℝ) (ha : a = p) (hb : b = q) (hr : p*q = r) :
    a*b = r := by rw [ha, hb, hr]
lemma read_pow (a : ℝ) (n : ℕ) (p r : ℝ) (ha : a = p) (hr : p^n = r) :
    a^n = r := by rw [ha, hr]

lemma read_neg (a p q : ℝ) (ha : a = p) (hq : rat (-1) 0 * p = q) :
    -a = q := by rw [ha, ← hq]; simp [rat]
lemma read_sub (a b p q r : ℝ) (ha : a = p) (hb : -b = q) (hr : p+q = r) :
    a-b = r := by rw [sub_eq_add_neg, ha, hb, hr]
lemma read_inv (a p q : ℝ) (ha : a = p) (hq : p⁻¹ = q) : a⁻¹ = q := by rw [ha, hq]
lemma read_div (a b p q r : ℝ) (ha : a = p) (hb : b⁻¹ = q) (hr : p*q = r) :
    a/b = r := by rw [div_eq_mul_inv, ha, hb, hr]

lemma read_nadd (a b : ℕ) (p q r : ℝ) (ha : (a:ℝ) = p) (hb : (b:ℝ) = q) (hr : p+q = r) :
    ((a+b:ℕ):ℝ) = r := by rw [Nat.cast_add, ha, hb, hr]
lemma read_nmul (a b : ℕ) (p q r : ℝ) (ha : (a:ℝ) = p) (hb : (b:ℝ) = q) (hr : p*q = r) :
    ((a*b:ℕ):ℝ) = r := by rw [Nat.cast_mul, ha, hb, hr]
lemma read_npow (a n : ℕ) (p r : ℝ) (ha : (a:ℝ) = p) (hr : p^n = r) :
    ((a^n:ℕ):ℝ) = r := by rw [Nat.cast_pow, ha, hr]

lemma up_le (a b : ℕ) : a ≤ b → (a:ℝ) ≤ b := Nat.cast_le.mpr
lemma up_lt (a b : ℕ) : a < b → (a:ℝ) < b := Nat.cast_lt.mpr
lemma up_eq (a b : ℕ) : a = b → (a:ℝ) = b := congrArg _

lemma down_le (a b : ℕ) : (a:ℝ) ≤ b → a ≤ b := Nat.cast_le.mp
lemma down_lt (a b : ℕ) : (a:ℝ) < b → a < b := Nat.cast_lt.mp
lemma down_eq (a b : ℕ) : (a:ℝ) = b → a = b := fun h => Nat.cast_injective h

lemma rewrite_atom (x a p : ℝ) (h : x = a) (g : a = p) : x = p := h.trans g
lemma turn (x y : ℝ) (h : x = y) : y = x := h.symm
lemma weaken (a b : ℝ) (h : a < b) : a ≤ b := h.le

lemma read_lower (x a p : ℝ) (h : a ≤ x) (ha : a = p) : p ≤ x := ha ▸ h
lemma read_strict (x a p : ℝ) (h : a < x) (ha : a = p) : p < x := ha ▸ h
lemma read_upper (x a p : ℝ) (h : x ≤ a) (ha : a = p) : x ≤ p := ha ▸ h

lemma nonneg (s : Bool) (p : ℝ) (h : Tint true s p) : 0 ≤ p := h.1
lemma atom_nonneg (x p : ℝ) (h : p ≤ x) (hp : 0 ≤ p) : 0 ≤ x := hp.trans h
lemma atom_pos (x p : ℝ) (h : p ≤ x) (hp : Tint true true p) : 0 < x :=
  lt_of_lt_of_le (hp.2 rfl : 0 < p) h
lemma atom_strict (x p : ℝ) (h : p < x) (hp : 0 ≤ p) : 0 < x := hp.trans_lt h
lemma nat_nonneg (n : ℕ) : 0 ≤ (n:ℝ) := Nat.cast_nonneg _

lemma done_le (a b p : ℝ) (s : Bool) (h : b-a = p) (g : Tint true s p) : a ≤ b :=
  sub_nonneg.mp (h.symm ▸ (g.1 : 0 ≤ p))
lemma done_lt (a b p : ℝ) (h : b-a = p) (g : Tint true true p) : a < b :=
  sub_pos.mp (h.symm ▸ (g.2 rfl : 0 < p))

lemma done_eq (a b p : ℝ) (s t : Bool) (h : b-a = p) (g : Tint true s p) (f : Tint false t p) :
    a = b :=
  (sub_eq_zero.mp (h.trans (le_antisymm (neg_nonneg.mp f.1) g.1))).symm

/-! ## Easy tails -/

lemma tint_cons (d s t : Bool) (x : ℝ) (i : ℤ) (a r : ℝ)
    (ha : Tint d s (node x i a Z)) (hr : Tint d t r) :
    Tint d (s || t) (node x i a r) := by
  rw [node, add_Z] at ha
  have eq (u v) : color d (u + v) = color d u + color d v := by
    cases d <;> simp [color]; exact add_comm ..
  rw [Tint, node, eq]
  refine ⟨add_nonneg ha.1 hr.1, fun h => ?_⟩
  rcases Bool.or_eq_true_iff.mp h with hs|ht
  · exact add_pos_of_pos_of_nonneg (ha.2 hs) hr.1
  · exact add_pos_of_nonneg_of_pos ha.1 (hr.2 ht)

lemma via_tail (d s : Bool) (x : ℝ) (j : ℤ) (a r : ℝ) (n : ℕ) (y : ℝ) (t : Bool)
    (hr : Tint (!d) t r) (hy : Lower x n y) (hp : 0 < y)
    (ht : Aim d s x j a r y) : Center d s x j a r n := by
  intro _
  -- At y the tail has already been paid for. So the
  -- coefficient of y has the right sign.
  have eq (v : ℝ) : color d (x^j*(v*a)+r) = v * (x^j * color d a) + color d r := by
    rw [mul_left_comm]
    cases d <;> simp [color]; exact add_comm ..
  have g := (show Tint d s _ from ht).1
  rw [eq] at g
  have tail : color d r ≤ 0 := by
    have h := hr.1
    cases d <;> simpa [color] using h
  have g' : 0 ≤ y * (x^j * color d a) := g.trans (add_le_of_nonpos_right tail)
  apply Tint.mono ht
  rw [eq, eq]
  exact add_le_add_left (mul_le_mul_of_nonneg_right hy (nonneg_of_mul_nonneg_right g' hp)) _

lemma powered_pos (x : ℝ) (n : ℕ) (y : ℝ) (hx : 0 < x) (hy : x^n=y) : 0 < y :=
  hy ▸ pow_pos hx _

lemma tinted_pos (x : ℝ) (h : Tint true true x) : 0 < x := h.2 rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Waterfall
