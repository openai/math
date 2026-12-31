module

public import OAI.NumberTheory.Langlands.Search.Tile.Units
public import OAI.NumberTheory.Langlands.Search.Tile.Balance

/-!
# Test covariance upper bound via meter

Normalized pairing increments against a test are dominated by a meter.
This turns the covariance of its lift against the sampled pulse into
a forecast involving the bill.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open Wald Packing

variable {g n k : ℕ} {L : Type} [CompleteLattice L] [Ranked L]
open scoped BigOperators

def fee (a u x : ℝ) := a + (u-a) * x

lemma fee_mem {a u x} (h : a ≤ u) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    fee a u x ∈ Set.Icc a u :=
  ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) hx),
    by unfold fee; linarith only [mul_le_of_le_one_right (sub_nonneg.mpr h) hx']⟩

/-- The meter dominates increments of pairing (in the given range). -/
def Meter.Above (J : Meter L) (a u : ℝ) (F : Score L) : Prop :=
  ∀ ⦃A B : L⦄, A ≤ B →
    (Score.ind B).pair F - (Score.ind A).pair F ≤
      a * (rk B - rk A) + (u-a) * (J.val B - J.val A)

lemma Meter.Above.gain {J : Meter L} {a u F} (h : J.Above a u F)
    (t : Tube g n L) :
    (Score.ind t.top).pair F - (Score.ind t.bot).pair F ≤
      fee a u (J.density t) * t.width := by
  rw [fee, add_mul, mul_assoc, J.density_mul]
  exact h t.le

namespace Kits

variable {K : Kits g n k} {w : World g n L} {p : Cfg g n}
  {r : Run g n k} (B : Book r) (l : r.Leaf)

variable (K w p) in
lemma diff_load (b : ℝ) (F : Score L) (e : Sample g n) :
    K.diff w B l (K.load p b F) e =
      ((Score.ind (K.tube w B l e).top).pair F - (Score.ind (K.tube w B l e).bot).pair F) *
        K.gain L * (b * sd p) := by
  rw [sub_mul, sub_mul]
  rfl

lemma Tuned.test_pulse [CutOK L] (h : K.Tuned w p) (hf : Fine g n)
    (hm : 0 < mean g n) {J : Meter L} {a u F} (hJ : J.Above a u F) :
    K.pulse w B l (K.load p 1 F) ≤
      p.Λ * (forecastRatio g n * fee a u (K.bill w J B l)) := by
  let s := spike l.shift
  let d := K.earning w J B l
  have pix (e) :
      K.diff w B l (K.load p 1 F) (B.targetCell l e) ≤
      (sd p * sand g n) * fee a u (d e) := by
    rw [diff_load, one_mul]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hJ.gain _) (h.toOK.gain_pos hf).le)
      (hf.sd_pos _ h.c_pos).le) ?_
    rw [h.toOK.tube_width (K.on_target B l e), ← h.toOK.width_gain]
    change fee a u (d e) * _ * _ * _ ≤ _
    exact le_of_eq (by ring)
  have av : (𝔼 e, s e * fee a u (d e)) = (mean g n / 2) * fee a u (K.bill w J B l) := by
    have exp (e) : s e * fee a u (d e) = a * s e + (u-a) * (s e * d e) := by
      unfold fee; ring
    simp_rw [exp]
    unfold s d
    rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect, avg_spike,
      fee, bill]
    field_simp
  calc
    _ ≤ T g n * ∑ e, (sd p * sand g n) * (s e * fee a u (d e)) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (T_pos' ..).le
      rw [mul_left_comm (sd p * _)]
      exact mul_le_mul_of_nonneg_left (pix e) (weight_nonneg ..)
    _ = _ := by
      rw [← Finset.mul_sum, mul_assoc (sd p), sand_sum, av,
        ← mul_assoc p.Λ, forecastRatio_eq _ h.c_pos]
      ring

end Kits
end OAI.NumberTheory.Langlands.Search.Tile
