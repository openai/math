module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Hinge

/-!
# Tolls

Toll(t,s): at width t, charge t+s against target. Toll is shortfall
vs t times target rank. Equivalently infimize
  (-degree Y) + t gap(U,Y) + s gap(Y,U).
Diagonal limit recovers negative degree.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open Filter Topology Ranked
open scoped NNReal

def levy {α : Type} (t s : ℝ) (u : α) : CutTilt α := [((t+s).toNNReal,u)]

lemma uses_levy {α : Type} {u : α} {p : α → Prop} (h : p u) (t s) :
    (levy t s u).Uses p := by simp [levy,h]

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] (φ : Degree L)

def toll (t s : ℝ) (u : L) := t * rk u - hm φ t (levy t s u)

namespace toll
variable {t s : ℝ}

lemma bound_iff (h : 0 ≤ t+s) (u : L) (z : ℝ) :
    z ≤ toll φ t s u ↔
      ∀ y, φ y ≤ ↑(t * gap u y + s * gap y u - z) := by
  rw [toll, le_sub_comm, ← EReal.coe_le_coe_iff, hm, Degree.coe_capacity]
  simp only [le_top, iSup_true, iSup_le_iff, Degree.add_charges_reward]
  congr! 1 with y
  have aux (x : EReal) (y z : ℝ) : (x + ↑y ≤ ↑z) = (x ≤ ↑(z-y)) := by
    rw [EReal.coe_sub, EReal.le_sub_iff_add_le (by simp) (by simp)]
  rw [Degree.reward, aux, aux]
  congr! 2
  simp [levy, Real.coe_toNNReal _ h, gap, inf_comm]
  ring


lemma nonneg (hp : ∀ x, φ x ≤ 0) (ht : 0 ≤ t) (hs : 0 ≤ s) (u : L) :
    0 ≤ toll φ t s u := by
  rw [bound_iff φ (by linarith)]
  exact fun y => (hp y).trans (EReal.coe_nonneg.mpr
    (by rw [sub_zero]; exact add_nonneg (mul_nonneg ht (gap_nonneg ..)) (mul_nonneg hs (gap_nonneg ..))))

lemma lower (h : 0 ≤ t+s) (u : L) :
    φ u ≤ ↑(-toll φ t s u) := by
  simpa only [gap_self, mul_zero, add_zero, zero_sub] using
    (bound_iff φ h u _).mp le_rfl u

lemma mono (h : 0 ≤ t+s) {t' s'} (ht : t ≤ t') (hs : s ≤ s') (u : L) :
    toll φ t s u ≤ toll φ t' s' u := by
  apply (bound_iff φ (by linarith) u _).mpr
  intro y
  refine ((bound_iff φ h u _).mp le_rfl y).trans (EReal.coe_le_coe_iff.mpr ?_)
  gcongr <;> exact gap_nonneg ..

lemma lip (ht : 0 ≤ t) (hs : 0 ≤ s) (u v : L) :
    toll φ t s u ≤ toll φ t s v + (t * gap u v + s * gap v u) := by
  rw [← sub_le_iff_le_add, bound_iff φ (by linarith)]
  intro y
  refine ((bound_iff φ (add_nonneg ht hs) u _).mp le_rfl y).trans (EReal.coe_le_coe_iff.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left (gap_triangle u v y) ht,
    mul_le_mul_of_nonneg_left (gap_triangle y v u) hs]

lemma pin (u : L) (r : ℝ≥0) : -toll φ r r u = hm.pin φ u r := by
  unfold toll hm.pin hm levy
  rw [neg_sub]
  have h :
      CutTilt.charges [( ((r:ℝ) + r).toNNReal, u)] =
      CutTilt.charges [(r,u),(r,u)] := by
    ext
    rw [CutTilt.charges_apply, CutTilt.charges_apply]
    congr! 2
    simp [add_mul]
  rw [h]

lemma limit (u : L) :
    Tendsto (fun r : ℝ≥0 => (↑(-toll φ r r u) : EReal)) atTop (𝓝 (φ u)) := by
  simp_rw [pin]
  exact hm.pin_tendsto ..

end toll
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
