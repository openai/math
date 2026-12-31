module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.YKit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Usual

/-!
# Bookkeeping powers of exp L
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

set_option autoImplicit false

class Tall (L : ℝ) : Prop where
  tall : 10 ≤ Real.exp L

/-- Unit of exponent k. -/
def cost (L : ℝ) (k : ℤ) : ℝ := Real.exp L ^ k

/-- Bound in cost units. -/
def BD {E : Type*} [Norm E] (L : ℝ) (k : ℤ) (x : E) : Prop :=
  ‖x‖ ≤ cost L k

section

variable (L : ℝ)

lemma cost_pos (k : ℤ) : 0 < cost L k := zpow_pos (Real.exp_pos _) _

lemma cost_add (i j : ℤ) : cost L (i+j) = cost L i * cost L j :=
  zpow_add₀ (Real.exp_pos _).ne' _ _

lemma cost_neg (i : ℤ) : cost L (-i) = (cost L i)⁻¹ := zpow_neg ..

lemma cost_zero : cost L 0 = 1 := zpow_zero _

lemma cost_one : cost L 1 = Real.exp L := zpow_one _

lemma cost_neg_natCast (k : ℕ) : cost L (-k) = (Real.exp L ^ k)⁻¹ := by
  rw [cost_neg, cost, zpow_natCast]

lemma cost_neg_ten : cost L (-10) = err L := cost_neg_natCast _ 10

variable [Tall L]

lemma tall_cost : 10 ≤ cost L 1 := (cost_one L).symm ▸ Tall.tall

lemma strictMono_cost : StrictMono (cost L) := by
  apply zpow_right_strictMono₀
  exact lt_of_lt_of_le (by norm_num) (Tall.tall (L := L))

variable {L} {i j : ℤ}

lemma cost_le (h : i ≤ j) : cost L i ≤ cost L j := (strictMono_cost L).monotone h

lemma cost_lt (h : i < j) : cost L i < cost L j := strictMono_cost L h

lemma add_cost_le (L : ℝ) [Tall L] (i j : ℤ) :
    cost L i + cost L j ≤ cost L (max i j + 1) := by
  rw [cost_add, mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show 2 ≤ cost L 1 from
    (by norm_num : (2:ℝ) ≤ 10).trans (tall_cost L)) (cost_pos ..).le)
  rw [two_mul]
  exact add_le_add (cost_le (le_max_left ..)) (cost_le (le_max_right ..))

end

namespace BD

section

variable {L : ℝ} {i j : ℤ} {E : Type*} [SeminormedAddCommGroup E] {x y : E}

lemma zero (L : ℝ) (i : ℤ) : BD L i (0 : E) :=
  (norm_zero.trans_le (cost_pos ..).le)

lemma le (h : BD L i x) : ‖x‖ ≤ cost L i := h

lemma imp (h : BD L i x) (he : y = x) : BD L i y := he ▸ h

lemma relax [Tall L] (h : BD L i x) (hij : i ≤ j) : BD L j x := h.le.trans (cost_le hij)

lemma neg (h : BD L i x) : BD L i (-x) := by simpa [BD] using h

lemma add [Tall L] (hx : BD L i x) (hy : BD L j y) : BD L (max i j + 1) (x+y) :=
  (norm_add_le _ _).trans ((add_le_add hx.le hy.le).trans (add_cost_le ..))

lemma sub [Tall L] (hx : BD L i x) (hy : BD L j y) : BD L (max i j + 1) (x-y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma sum {A : Type*} [Fintype A] {x : A → E} (h : ∀ a, BD L i (x a))
    (hc : (Fintype.card A : ℝ) ≤ Real.exp L) :
    BD L (1+i) (∑ a, x a) := by
  unfold BD
  rw [cost_add, cost_one]
  refine (norm_sum_le _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun a _ => (h a).le)).trans
    (by simpa using mul_le_mul_of_nonneg_right hc (cost_pos L i).le)

lemma sum_fin {n : ℕ} (hc : (n : ℝ) ≤ Real.exp L) {x : Fin n → E}
    (h : ∀ a, BD L i (x a)) :
    BD L (1+i) (∑ a, x a) :=
  sum h (by simpa using hc)

lemma norm (h : BD L i x) : BD L i ‖x‖ :=
  (norm_norm _).trans_le h.le

end

lemma mul {L : ℝ} {i j : ℤ} {R : Type*} [SeminormedRing R] {x y : R}
    (hx : BD L i x) (hy : BD L j y) : BD L (i+j) (x*y) := by
  rw [BD, cost_add]
  exact (norm_mul_le _ _).trans (mul_le_mul hx.le hy.le (norm_nonneg _) (cost_pos ..).le)

section

open scoped ComplexConjugate

variable {L : ℝ} {i j : ℤ} {x y : ℝ} {z : ℂ}

lemma abs_le (h : BD L i x) : |x| ≤ cost L i := h

lemma to_le (h : BD L i x) : x ≤ cost L i := (le_abs_self _).trans h.abs_le

lemma nn (hx : 0 ≤ x) (h : x ≤ cost L i) : BD L i x := (abs_of_nonneg hx).trans_le h

lemma cost_self (L : ℝ) (i : ℤ) : BD L i (cost L i) := nn (cost_pos ..).le le_rfl

lemma ofReal (h : BD L i x) : BD L i (x : ℂ) := (Complex.norm_real _).trans_le h.le

lemma re (h : BD L i z) : BD L i z.re := (Complex.abs_re_le_norm _).trans h.le

lemma im (h : BD L i z) : BD L i z.im := (Complex.abs_im_le_norm _).trans h.le

lemma conj_bd (h : BD L i z) : BD L i (conj z) := (Complex.norm_conj _).trans_le h.le

lemma of_re_im [Tall L] (hre : BD L i z.re) (him : BD L i z.im) :
    BD L (i+1) z :=
  (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add hre.le him.le).trans (by simpa using add_cost_le L i i))

lemma floor (L x : ℝ) : BD L 0 ((⌊x⌋ : ℝ) - x) := by
  rw [BD, cost_zero, Real.norm_eq_abs, _root_.abs_le]
  exact ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩

end

end BD

/-- Large modulus. -/
class Huge (L : ℝ) (n : ℕ) : Prop where
  huge : cost L 2000 ≤ (n : ℝ)

section

variable (L : ℝ) (n : ℕ) [Huge L n]

include L

lemma huge_pos : (0 : ℝ) < n := (cost_pos L 2000).trans_le Huge.huge

lemma huge_neZero : NeZero n := ⟨(by exact_mod_cast (huge_pos L n).ne')⟩

lemma huge_inv : BD L (-2000) ((n : ℝ)⁻¹) :=
  BD.nn (by positivity) (by
    rw [cost_neg L 2000]
    exact inv_anti₀ (cost_pos ..) Huge.huge)

end

namespace Usual

variable {A : Type*} [Finite A] {L : ℝ} {i j : ℤ} {p q : A → Prop}

omit [Finite A] in
lemma relax [Tall L] (hp : Usual (cost L i) p) (h : i ≤ j) : Usual (cost L j) p :=
  hp.mono (cost_le h)

lemma meet [Tall L] (hp : Usual (cost L i) p) (hq : Usual (cost L j) q) :
    Usual (cost L (max i j + 1)) (fun a => p a ∧ q a) :=
  (hp.and hq).mono (add_cost_le ..)

lemma all_fin {n : ℕ} (hc : (n : ℝ) ≤ Real.exp L) {p : Fin n → A → Prop}
    (h : ∀ i, Usual (cost L j) (p i)) :
    Usual (cost L (1+j)) (fun a => ∀ i, p i a) :=
  (all h).mono (by rw [Nat.card_fin, cost_add, cost_one]; gcongr; exact (cost_pos ..).le)

end Usual

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
