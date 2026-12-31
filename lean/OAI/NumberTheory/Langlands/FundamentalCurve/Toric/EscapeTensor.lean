module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Escape
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.EscapeChart
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Link.Swap
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shot
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Admit.AdmitBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSMetric

/-!
# Preserving escape by a midpoint argument
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}
variable [NeutralTensor R] {p : Bank R rel} {S : Cell rel A}
variable {Z W : Reg R}
open Link BS

omit [NeutralTensor R] in
private lemma quad (x y u v : BS A) (h : x.d v = y.d u) :
    (x.mid y).d (u.mid v) ^ 2 + (x.mid u).d (y.mid v) ^ 2 ≤ x.d v ^ 2 := by
  have l (x y u v : BS A) :
      (x.mid y).d (u.mid v) ^ 2 ≤
        (x.d u ^ 2 + x.d v ^ 2 + y.d u ^ 2 + y.d v ^ 2 -
          x.d y ^ 2 - u.d v ^ 2)/4 := by
    have h := d_mid_sq x y (u.mid v)
    have i := d_mid_sq u v x
    have j := d_mid_sq u v y
    rw [d_comm _ x, d_comm u x, d_comm v x] at i
    rw [d_comm _ y, d_comm u y, d_comm v y] at j
    linarith
  have i := l x y u v
  have j := l x u y v
  rw [d_comm u y] at j
  rw [h] at i j ⊢
  linarith

namespace Escape

lemma vacuous {e f : On A Z} {u : ℝ} (h : u ≤ 0) :
    Escape p S e f u := fun k => (not_lt.mpr h k).elim

lemma scale {e f : On A Z} {u r : ℝ} (a : Escape p S e f u) (hr : 0 ≤ r) :
    Escape p (S.scale r) e f (r^2*u) := by
  intro h E F b
  have rp : 0 < r := hr.lt_of_ne (by rintro rfl; simp at h)
  have up : 0 < u := pos_of_mul_pos_right h (sq_nonneg _)
  have x := a up (b.unscale rp)
  have y (g : On A Z) :
      (ending g).see (F.scale r⁻¹) = ((ending g).see F).scale r⁻¹ := by
    rw [Shot.scale_see]
    simp only [Shot.scale, ending, zero_scale]
  rw [y, y, d_scale _ _ (inv_pos.mpr rp).le, mul_pow, inv_pow] at x
  exact (lt_inv_mul_iff₀ (by positivity : 0 < r^2)).mp x

private lemma see_mid_rev (g : Shot A Z) (F G : BS (B ⊗ᵣ A)) :
    (g.see F).mid (g.see G) = g.see (F.mid G) :=
  (g.mix_see _ _ (by constructor <;> norm_num)).symm

lemma zip [Fintype ι] (api : AdmitEstimates p)
    {T : Cell rel B} (s : S.Legal) (t : T.Legal)
    {e f : On A Z} {g h : On B W} {u v : ℝ}
    (a : Escape p S e f u) (b : Escape p T g h v) (swap : Swap g h) :
    Escape p (S.tensor T) (e.zip g) (f.zip h) (u+v) := by
  intro pos E F z
  obtain ⟨L,R'⟩ := api.restrict s t z
  let k (e : On A Z) (g : On B W) := (ending (e.zip g)).see F
  refine lt_of_lt_of_le ?_ (quad (k e g) (k e h) (k f g) (k f h)
    (swap.diagonal_d e f F))
  have l (hp : 0 < u) : u < ((k e g).mid (k e h)).d ((k f g).mid (k f h)) ^ 2 := by
    unfold k
    rw [← d_mv _ _ (chartL ..)]
    simp only [mv_mid, runL, see_mid_rev]
    exact a hp (((L.widen W).move _).mid ((L.widen W).move _))
  have r (hp : 0 < v) : v < ((k e g).mid (k f g)).d ((k e h).mid (k f h)) ^ 2 := by
    unfold k
    rw [← d_mv _ _ (chartR ..)]
    simp only [mv_mid, runR, see_mid_rev]
    exact b hp (((R'.widen Z).move _).mid ((R'.widen Z).move _))
  rcases le_or_gt u 0 with i|i
  · exact add_lt_add_of_le_of_lt (i.trans (sq_nonneg _)) (r (by linarith))
  rcases le_or_gt v 0 with j|j
  · exact add_lt_add_of_lt_of_le (l i) (j.trans (sq_nonneg _))
  exact add_lt_add (l i) (r j)

end Escape
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
