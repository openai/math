module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Admit
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSIndep
import OAI.NumberTheory.Langlands.ScoreTensorGrid

/-!
# Cell algebra
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}

namespace Fleet
variable {X : Fleet rel A} {Y : Fleet rel B} {x y : ℝ}

lemma Box.mono (h : X.Box x) (k : x ≤ y) : X.Box y :=
  ⟨h.nonneg.trans k, fun i => (h.range i).mono (neg_le_neg k) k, h.center⟩

lemma box_zero : (0 : Fleet rel A).Box 0 :=
  ⟨le_rfl, fun i => by rw [zero_apply, neg_zero]; exact ⟨le_rfl, le_rfl⟩,
    fun i => by simp⟩

lemma Box.scale (h : X.Box x) {r : ℝ} (hr : 0 ≤ r) :
    (X.scale r).Box (r*x) where
  nonneg := mul_nonneg hr h.nonneg
  range i := by
    rw [scale_apply, BS.scale_s, ← mul_neg]
    exact (h.range i).scale hr
  center i := by rw [scale_apply, BS.mean_scale _ hr, h.center, mul_zero]

lemma Box.tensor [NeutralTensor R] (h : X.Box x) (k : Y.Box y) :
    (X.tensor Y).Box (x+y) where
  nonneg := add_nonneg h.nonneg k.nonneg
  range i := by
    rw [tensor_apply, BS.tensor_s, neg_add, Score.tensor]
    exact Score.InRange.tensor _ (h.range i) (k.range i)
  center i := by rw [tensor_apply, BS.mean_tensor, h.center, k.center, add_zero]

lemma scale_scale (X : Fleet rel A) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (X.scale r).scale t = X.scale (t*r) :=
  ext fun i => BS.scale_scale (X i) hr ht

lemma scale_one (X : Fleet rel A) : X.scale 1 = X :=
  ext fun i => BS.scale_one (X i)
end Fleet

namespace Cell
variable {S : Cell rel A} {T : Cell rel B}

lemma legal_zero : (0 : Cell rel A).Legal :=
  ⟨Fleet.box_zero.mono zero_le_one, zero_lt_one, le_rfl⟩

lemma Legal.scale (h : S.Legal) {r : ℝ} (hr : 0 ≤ r) :
    (S.scale r).Legal := by
  unfold Cell.scale
  split
  · exact ⟨h.box.scale hr, mul_pos (by assumption) h.pos,
      mul_le_mul_of_nonneg_left h.le hr⟩
  · have e : r = 0 := by linarith
    subst r
    rw [show S.x.scale 0 = 0 from Fleet.ext (fun i => BS.scale_zero (S.x i))]
    exact legal_zero

lemma Legal.tensor [NeutralTensor R] (h : S.Legal) (k : T.Legal) : (S.tensor T).Legal :=
  ⟨h.box.tensor k.box, lt_min h.pos k.pos,
    (min_le_left ..).trans (h.le.trans (le_add_of_nonneg_right k.box.nonneg))⟩

lemma scale_inv_scale (S : Cell rel A) {r : ℝ} (hr : 0 < r) :
    (S.scale r).scale r⁻¹ = S := by
  simp only [scale, ite_eq_left hr, ite_eq_left (inv_pos.mpr hr), Fleet.scale_scale _ hr.le
    (inv_pos.mpr hr).le, inv_mul_cancel₀ hr.ne', Fleet.scale_one,
    inv_mul_cancel_left₀ hr.ne']

end Cell
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
