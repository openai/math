module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Budgets for adjusting deep readings
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Anchor

open Real

variable {K r : ℕ}

def s (K r : ℕ) : ℕ := K + r + 100

def big (K r : ℕ) : ℕ := 10 * s K r ^ 3

/-- To keep constants opaque during arithmetic, use S as a variable. -/
structure Enough (K r : ℕ) (S T : ℝ) : Prop where
  large : (K:ℝ) + r + 100 ≤ S
  time : 1 ≤ T

lemma big_val : (big K r : ℝ) = 10 * (s K r : ℝ)^3 := by simp [big]

lemma big_gt (K r : ℕ) : K < big K r := by
  have : K < s K r := by unfold s; omega
  refine this.trans_le ?_
  have : s K r ≤ s K r ^ 3 := by exact Nat.le_self_pow (by decide) _
  unfold big
  omega

lemma enough (H : ℕ) {T : ℝ} (h : 1 ≤ T) : Enough K r (s K (r+H)) T :=
  ⟨by unfold s; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) H],h⟩

/-- Intermediate smaller radix. -/
structure Coarse (K : ℕ) (T : ℝ) (N D : ℕ) : Prop where
  power : ∃ k : ℕ, D = 5 ^ k
  le : log D ≤ log N - ((K:ℝ)+1)*T
  ge : log N - ((K:ℝ)+4)*T ≤ log D
  half : log N ≤ 2 * log D
  large : K * T ≤ log D
  pos : 0 < log D

namespace Enough

variable {S T : ℝ} (h : Enough K r S T)
include h

lemma s100 : 100 ≤ S := by
  linarith [h.large, Nat.cast_nonneg (α:=ℝ) K, Nat.cast_nonneg (α:=ℝ) r]

lemma k : (K:ℝ) + 4 ≤ S := by linarith [h.large, Nat.cast_nonneg (α:=ℝ) r]

lemma dim : (r:ℝ) + 4 ≤ S := by linarith [h.large, Nat.cast_nonneg (α:=ℝ) K]

lemma sp : 0 < S := by linarith [h.s100]

lemma tp : 0 < T := by linarith [h.time]

lemma sq : 100 * S ≤ S^2 := by nlinarith [h.s100]

lemma cube : 100 * S^2 ≤ S^3 := by nlinarith [h.s100, sq_nonneg S]

lemma coarse {N : ℕ} (large : 10*S^3 * T ≤ log N) :
    ∃ D, Coarse K T N D := by
  let x := log N - ((K:ℝ)+1)*T
  have lb : 3*((K:ℝ)+4)*T ≤ log N :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [h.k, h.sq, h.cube, h.sp]) h.tp.le) large
  have KT : 0 ≤ K*T := mul_nonneg (Nat.cast_nonneg _) h.tp.le
  have pos : 0 ≤ x := by dsimp [x]; linarith [h.tp]
  have p : 0 < log 5 := log_pos (by norm_num)
  have m : log 5 ≤ 3 := by
    rw [log_le_iff_le_exp (by norm_num), show (3:ℝ)=1+2 by norm_num, exp_add]
    nlinarith [add_one_le_exp 1, add_one_le_exp 2]
  let j := ⌊x / log 5⌋₊
  let D : ℕ := 5^j
  have l : log D = j * log 5 := by simp [D, log_pow]
  have le : log D ≤ x := by rw [l]; exact (le_div_iff₀ p).mp (Nat.floor_le (by positivity))
  have ge : x ≤ log D + 3 := by
    have : x < (j+1)*log 5 := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
    linarith
  refine ⟨D,⟨j,rfl⟩,le,?_,?_,?_,?_⟩ <;> unfold x at ge <;> linarith [h.time]

end Enough

lemma pos_cast (n : ℕ) [NeZero n] : 0 < (n:ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)

namespace Coarse

variable {T : ℝ} {N D : ℕ} (c : Coarse K T N D)
include c

lemma nz : NeZero D := by
  obtain ⟨k,rfl⟩ := c.power
  exact ⟨by positivity⟩

lemma real_pos : 0 < (D:ℝ) := by have := c.nz; exact pos_cast D

lemma le_log (t : 0 ≤ T) : log D ≤ log N :=
  le_trans c.le (sub_le_self _ (by positivity))

variable [NeZero N]

lemma small : (D:ℝ) ≤ N * exp (-((K:ℝ)+1) * T) := by
  have p := pos_cast N
  rw [← log_le_log_iff c.real_pos (by positivity),
      log_mul (by positivity) (by positivity), log_exp, neg_mul]
  exact c.le

lemma ratio : (N:ℝ) / D ≤ exp (((K:ℝ)+4)*T) := by
  have := c.real_pos
  have p := pos_cast N
  rw [← log_le_log_iff (by positivity) (by positivity),
      log_div (by positivity) (by positivity), log_exp]
  linarith [c.ge]

lemma ratio' (t : 0 ≤ T) : (D:ℝ) / N ≤ 1 := by
  have p := pos_cast N
  rw [div_le_one (by positivity), ← log_le_log_iff c.real_pos (by positivity)]
  exact c.le_log t

lemma theta {n x : ℝ} (hx : N * |x| ≤ n * exp T) :
    D * |x| ≤ n * exp (-(K:ℝ)*T) := by calc
  _ ≤ _ := mul_le_mul_of_nonneg_right c.small (abs_nonneg _)
  _ = N * |x| * exp (-((K:ℝ)+1) * T) := by ring
  _ ≤ _ := mul_le_mul_of_nonneg_right hx (exp_pos _).le
  _ = _ := by rw [mul_assoc, ← exp_add]; ring_nf

end Coarse

/-- Width on either side for a carry of size at most B+1. -/
def limit (B : ℝ) := ⌈B+1⌉₊

def price (B : ℝ) := log (2 * limit B + 1)

namespace Enough

variable {S T : ℝ} (h : Enough K r S T)
include h

lemma st : 100 ≤ S*T := by nlinarith [h.s100, h.time]

lemma slack (x : ℝ) (hx : 0 ≤ x) :
    2*exp x + 10 ≤ exp (x+S*T) := by
  rw [exp_add]
  nlinarith [one_le_exp hx, add_one_le_exp (S*T), h.st]

lemma price_le : price (exp (2*S*T)) ≤ 3*S*T := by
  rw [price, log_le_iff_le_exp (by positivity), show 3*S*T = 2*S*T+S*T by ring]
  refine le_trans ?_ (h.slack _ (by linarith [h.st]))
  rw [limit]
  have := Nat.ceil_lt_add_one (show 0 ≤ exp (2*S*T)+1 by positivity)
  linarith

lemma exp_ge : S ≤ exp (S*T) := by
  nlinarith [add_one_le_exp (S*T), h.sp, h.time]

lemma pay {J d out : ℝ} (j : 1 ≤ J) (dp : 0 ≤ d) (dJ : d ≤ J*S)
    (o : out ≤ 3*S*T) :
    out + d * price (exp (2*S*T)) ≤ J * (S^3*T) := by
  have s := h.sp
  have t := h.tp
  calc
    _ ≤ 3*S*T + d * (3*S*T) := by gcongr; exact h.price_le
    _ ≤ J*(3*S*T) + J*S * (3*S*T) := by
      apply add_le_add (le_mul_of_one_le_left (by positivity) j)
      gcongr
    _ = J*((3*S + 3*S^2)*T) := by ring
    _ ≤ _ := by
      have : 0 ≤ J := by linarith
      gcongr
      linarith [h.sq,h.cube]

omit h in
private lemma rescale {e N D J : ℝ} (jp : 0 < J) (dp : 0 < D) (dn : D ≤ N)
    (gap : N-D ≤ e) :
    |1 / √(J*N) - 1 / √(J*D)| * √(J*N) ≤ √(J*e) / √(J*D) := by
  have np : 0 < N := dp.trans_le dn
  have n := sq_sqrt (show 0 ≤ J*N by positivity)
  have d := sq_sqrt (show 0 ≤ J*D by positivity)
  have nd : √(J*D) ≤ √(J*N) := by gcongr
  have dif : √(J*N) - √(J*D) ≤ √(J*e) := by
    have ep : 0 ≤ e := by linarith
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (by positivity)]
    nlinarith [sqrt_nonneg (J*D), mul_le_mul_of_nonneg_left gap jp.le]
  rw [abs_of_nonpos (sub_nonpos.mpr (by gcongr))]
  have : 0 < √(J*D) := by positivity
  have : 0 < √(J*N) := by positivity
  field_simp
  linarith

private lemma fee {N D J : ℝ} (jp : 0 < J) (dp : 0 < D) (dn : D ≤ N)
    (gap : N-D ≤ S^3*T) (half : N ≤ 2*D) :
    |1 / √(J*N) - 1 / √(J*D)| * √(J*N) +
      1 / √(J*D) * (√(J*(S^3*T)) + √(J*(S^3*T))) ≤ 10*S^3 * √(T/N) := by
  refine le_trans (add_le_add_left (rescale jp dp dn gap) _) ?_
  have np := dp.trans_le dn
  have s := h.sp
  have t := h.tp
  calc
    _ = 3 * (√(J*(S^3*T)) / √(J*D)) := by ring
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, div_pow, sq_sqrt (by positivity), sq_sqrt (by positivity),
        mul_pow (10*S^3), sq_sqrt (by positivity)]
      field_simp
      have : 1 ≤ S^3 := one_le_pow₀ (by linarith [h.s100])
      nlinarith

/-- Distance bookkeeping for a pair of tag rays (either both hot or both cold),
charged in their respective temperature units. -/
lemma temperature {N D : ℕ} (c : Coarse K T N D)
    {X : Type*} [PseudoMetricSpace X] (f g : ℝ → X)
    {J : ℝ} (j : 1 ≤ J)
    (df : ∀ x y, dist (f x) (f y) ≤ |x-y| * √(J * log N))
    (compare : ∀ x, 0 ≤ x → dist (f x) (g x) ≤
      x * (√(J*(S^3*T)) + √(J*(S^3*T)))) :
    dist (f (1/√(J*log N))) (g (1/√(J*log D))) ≤
      10*S^3 * √(T / log N) := by
  refine le_trans (dist_triangle _ (f (1/√(J*log D))) _) ?_
  refine le_trans (add_le_add (df ..) (compare _ (by positivity))) ?_
  have gap : log N - log D ≤ S^3*T := calc
    _ ≤ ((K:ℝ)+4)*T := by linarith [c.ge]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [h.sq, h.cube, h.k, h.sp]) h.tp.le
  exact h.fee (by linarith) c.pos (c.le_log h.tp.le) gap c.half

end Enough
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Anchor
