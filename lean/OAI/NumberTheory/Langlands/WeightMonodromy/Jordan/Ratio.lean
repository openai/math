module

public import OAI.ArithmeticGeometry.Langlands.Codec.Digits
public import OAI.ArithmeticGeometry.Langlands.Word.Red
public import Mathlib.NumberTheory.NumberField.House

/-!
# Soaring precision gives an algebraic ratio

Mixed-place arithmetic, for the comparison of two monodromy - quotient operators.
At every sufficiently large scale we have a short pair of integers matching
the requested two local slopes to high precision. The ratio stabilizes and
gives a global element realizing the two slopes exactly.

This is the determinant argument from the manuscript (inertia, late
algebraicity argument), with boxes shrunk slightly using extracted slack.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
namespace Ratio

open ArithmeticGeometry.Langlands

open Filter NumberField
open Real (exp)

variable {E : Type} [Field E] [NumberField E]
variable {K L : Type}
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

variable {n : ℕ}

/-- Shrinking house radii by an unbounded factor. -/
def Tiny (R : ℕ → ℝ) : Prop := ∀ C : ℝ, ∀ᶠ n : ℕ in atTop, C * R n < exp n

theorem Tiny.mul {R} (h : Tiny R) (D : ℝ) : Tiny (fun n ↦ D * R n) :=
  fun C ↦ by simpa only [← mul_assoc] using h (C * D)

/-- Precision clock (scale `n` is a log-house radius). -/
structure Clock (c : Codec E K) where
  t : ℕ → ℕ
  mono : Monotone t
  space : ∀ n : ℕ, ∀ x : 𝓞 E, c.red (t n) x = 0 → house (x : E) < exp n → x = 0

variable {c : Codec E K} {d : Codec E L}

def Apart (A : Clock c) (B : Clock d) : Prop :=
  ∀ n : ℕ, ∀ x : 𝓞 E, c.red (A.t n) x = 0 → d.red (B.t n) x = 0 →
    house (x : E) < exp n * exp n → x = 0

def Match (A : Clock c) (n : ℕ) (a : K) (x y : 𝓞 E) : Prop :=
  c.red (A.t n) y = Word.red _ a * c.red _ x

theorem Match.down {A : Clock c} {a x y} (h : Match A n a x y) {m : ℕ} (hm : m ≤ n) :
    Match A m a x y := by
  unfold Match
  exact (c.reduce_red (A.mono hm) y).symm.trans <| by
    rw [h, map_mul, Word.reduce_red, Codec.reduce_red]

private theorem det {A : Clock c} {a x y z w} (h : Match A n a x y)
    (k : Match A (n + 1) a z w) : c.red (A.t n) (y * z - w * x) = 0 := by
  rw [map_sub, map_mul, map_mul, h, k.down (Nat.le_succ n)]
  ring

private theorem house_sub (x y : E) : house (x - y) ≤ house x + house y := by
  rw [house, map_sub]
  exact norm_sub_le ..

variable {R : ℕ → ℝ} {A : Clock c} {B : Clock d} {a : K} {b : L}

structure Short (r : ℝ) (x y : 𝓞 E) : Prop where
  nz : x ≠ 0
  hx : house (x : E) ≤ r
  hy : house (y : E) ≤ r

private theorem house_det (hR : Tiny R) :
    ∀ᶠ n in atTop, ∀ x y z w : 𝓞 E, Short (R n) x y → Short (R (n + 1)) z w →
      house (↑(y * z - w * x) : E) < exp n * exp n := by
  filter_upwards [hR 2, (tendsto_add_atTop_nat 1).eventually (hR (exp 1))]
    with n hn hn' x y z w h k
  have hl : R (n + 1) < exp n := by
    apply lt_of_mul_lt_mul_left _ (Real.exp_pos 1).le
    simpa [Real.exp_add, mul_comm] using hn'
  have pos := (house_nonneg _).trans h.hx
  calc
    _ ≤ house (y : E) * house (z : E) + house (x : E) * house (w : E) := by
          rw [mul_comm w]
          exact (house_sub ..).trans (add_le_add (house_mul_le ..) (house_mul_le ..))
    _ ≤ 2 * R n * exp n := by
          rw [two_mul, add_mul]
          exact add_le_add (mul_le_mul h.hy (k.hx.trans hl.le) (house_nonneg _) pos)
            (mul_le_mul h.hx (k.hy.trans hl.le) (house_nonneg _) pos)
    _ < _ := mul_lt_mul_of_pos_right hn (Real.exp_pos _)

private theorem pin (hR : Tiny R) (ha : ‖a‖ ≤ 1) {q : E}
    (h : ∀ᶠ n in atTop, ∃ x y : 𝓞 E, Short (R n) x y ∧ Match A n a x y ∧
      (y : E) = q * x) :
    c.emb q = a := by
  by_contra ne
  let p := (resChar K).val
  have pos : 1 < (p : ℝ) := by exact_mod_cast (resChar K).property.one_lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
    (inv_lt_one_of_one_lt₀ pos)
  let m := p ^ k
  obtain ⟨n, ⟨x, y, hxy, e, eq⟩, tiny⟩ := (h.and (hR m)).exists
  have small : ‖c.emb q - a‖ * ‖c.emb x‖ ≤ ((p : ℝ) ^ A.t n)⁻¹ := by
    let i : integers K := ⟨a, ha⟩
    rw [← norm_mul, sub_mul, ← map_mul, ← eq]
    exact Word.mk_eq.mp (show Word.mk (A.t n) (c.int y) =
        Word.mk (A.t n) (i * c.int x) from by
      rw [map_mul, ← Word.red_val i]; exact e)
  have nz : (m : 𝓞 E) ≠ 0 := by
    exact_mod_cast pow_ne_zero k (resChar K).property.ne_zero
  refine mul_ne_zero nz hxy.nz (A.space n _ ?_ ?_)
  · rw [Codec.red_apply, Word.mk_eq_zero, Codec.coe_int]
    push_cast
    rw [map_mul, map_natCast, norm_mul, show (m : K) = (p : K)^k from Nat.cast_pow ..,
      norm_pow, norm_resChar]
    exact (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)).trans small
  · push_cast
    rw [house_nat_mul]
    exact (mul_le_mul_of_nonneg_left hxy.hx (by positivity)).trans_lt tiny

theorem global (apart : Apart A B) (hR : Tiny R) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (h : ∀ᶠ n in atTop, ∃ x y : 𝓞 E,
      Short (R n) x y ∧ Match A n a x y ∧ Match B n b x y) :
    ∃ q, c.emb q = a ∧ d.emb q = b := by
  obtain ⟨n₀, h₀⟩ := eventually_atTop.mp (h.and (house_det (E := E) hR))
  obtain ⟨u, v, huv, ma, mb⟩ := (h₀ n₀ le_rfl).1
  let q := (v : E) / u
  have each : ∀ᶠ n in atTop, ∃ x y : 𝓞 E,
      Short (R n) x y ∧ Match A n a x y ∧ Match B n b x y ∧ (y : E) = q * x := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    induction n, hn using Nat.le_induction with
    | base =>
      exact ⟨u, v, huv, ma, mb,
        (div_mul_cancel₀ _ (RingOfIntegers.coe_ne_zero_iff.mpr huv.nz)).symm⟩
    | succ n hn ih =>
      obtain ⟨x, y, hxy, xa, xb, eq⟩ := ih
      obtain ⟨z, w, hzw, za, zb⟩ := (h₀ (n + 1) (Nat.le_succ_of_le hn)).1
      refine ⟨z, w, hzw, za, zb, ?_⟩
      have rel : y * z = w * x := sub_eq_zero.mp
        (apart n _ (det xa za) (det xb zb) ((h₀ n hn).2 _ _ _ _ hxy hzw))
      have rel' : (y : E) * z = w * x := congrArg (fun t : 𝓞 E ↦ (t : E)) rel
      apply mul_right_cancel₀ (show (x : E) ≠ 0 from RingOfIntegers.coe_ne_zero_iff.mpr hxy.nz)
      rw [← rel', eq]
      ring
  refine ⟨q, pin (A := A) hR ha ?_, pin (A := B) hR hb ?_⟩
  · exact each.mono fun n ⟨x, y, hxy, xa, _, eq⟩ ↦ ⟨x, y, hxy, xa, eq⟩
  · exact each.mono fun n ⟨x, y, hxy, _, xb, eq⟩ ↦ ⟨x, y, hxy, xb, eq⟩

end Ratio
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
