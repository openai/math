module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.Pay
public import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotPay
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps
import OAI.NumberTheory.Langlands.FlagOps

/-!
# Metric on static paintings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel

open MeasureTheory.Langlands

variable {K : Sky} {S : Static} {F : Surface K S}
  {A : Alphabet} {X : Shape K}
variable (p : Pixel X) (h : F.SlotLaw)
include h
variable (x y : p.pane → S.Flag A)

theorem paint_zero : p.paint F (fun _ => (0 : S.Flag A)) = 0 := by
  rw [paint_const _ h, Screen.play_zero]

theorem pair_paint :
    (p.paint F x).pair (p.paint F y) = ∑ i, p.wt i * (x i).pair (y i) := by
  rw [(p.split h).pair_eq]
  simp only [p.proj_paint h, Screen.pair_play, ← mul_assoc, p.wt_mul_rank h]

theorem mean_paint :
    (p.paint F x).mean = ∑ i, p.wt i * (x i).mean := by
  rw [(p.split h).mean_eq]
  simp only [p.proj_paint h, Screen.mean_play, ← mul_assoc, p.wt_mul_rank h]

theorem d1_paint :
    (p.paint F x).d1 (p.paint F y) = ∑ i, p.wt i * (x i).d1 (y i) := by
  rw [(p.split h).d1_eq]
  simp only [p.proj_paint h, Screen.d1_play, ← mul_assoc, p.wt_mul_rank h]

theorem dist_paint_sq :
    dist (p.paint F x) (p.paint F y) ^ 2 = ∑ i, p.wt i * dist (x i) (y i) ^ 2 := by
  rw [(p.split h).dist_sq_eq]
  simp only [p.proj_paint h, Screen.dist_play, mul_pow]
  simp only [pow_two, ← mul_assoc, p.wt_mul_rank h]

theorem paint_clip (a b : ℝ) :
    p.paint F (fun i => (x i).clip a b) = (p.paint F x).clip a b := by
  apply p.flag_ext h
  intro i
  simp only [p.proj_paint h, Score2.clip, Screen.play_sup, Screen.play_inf,
    Screen.play_constant, Beam.flag_sup_constant, Beam.flag_inf_constant]

variable {x y}

theorem paint_range {a b : ℝ} (hr : ∀ i, (x i).InRange a b) :
    (p.paint F x).InRange a b := by
  rw [(p.split h).inRange_iff]
  intro i
  rw [p.proj_paint h]
  exact Screen.play_inRange _ (hr i)

lemma sum_le {a : ℝ} (ha : 0 ≤ a) {f : p.pane → ℝ}
    (hf : ∀ i, 0 < (p.shape i).mass → f i ≤ a) :
    ∑ i, p.wt i * f i ≤ a := calc
  _ ≤ ∑ i, p.wt i * a := Finset.sum_le_sum fun i _ => by
    rcases (p.wt_nonneg i).eq_or_lt with e|e
    · simp [← e]
    · exact mul_le_mul_of_nonneg_left (hf i (p.mass_pos e)) e.le
  _ ≤ a := by
    rw [← Finset.sum_mul, p.sum_wt_rank h]
    exact mul_le_of_le_one_left ha (Rack.rank_le_one _)

theorem dist_paint_le' {a : ℝ} (ha : 0 ≤ a)
    (hd : ∀ i, 0 < (p.shape i).mass → dist (x i) (y i) ≤ a) :
    dist (p.paint F x) (p.paint F y) ≤ a := by
  apply le_of_sq_le_sq _ ha
  rw [p.dist_paint_sq h]
  exact p.sum_le h (sq_nonneg _) fun i hi => pow_le_pow_left₀ dist_nonneg (hd i hi) _

theorem dist_paint_le {a : ℝ}
    (hd : ∀ i, dist (x i) (y i) ≤ a) :
    dist (p.paint F x) (p.paint F y) ≤ a :=
  p.dist_paint_le' h (dist_nonneg.trans (hd (Classical.ofNonempty))) fun i _ => hd i

theorem norm_paint_le {a : ℝ}
    (hd : ∀ i, dist (x i) 0 ≤ a) :
    dist (p.paint F x) 0 ≤ a := by
  rw [← p.paint_zero h]
  exact p.dist_paint_le h hd

omit h in
theorem static_toll_le {Y : Screen S} (c : Fee Y) {R : ℝ} {z : S.Flag A}
    (hz : z.InRange (-R) R) :
    c.toll R (Y.play z) ≤ ↑(2 * R * c.total : ℝ) := by
  rw [Fee.toll, Fee.pay_play, ← EReal.coe_add, ← add_mul]
  have hm : z.mean ≤ R := by
    simpa using Score.mean_monotone z.l2.l1 (Score.bounded_constant R).l2.l1 hz.2
  exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_right (by linarith) c.total_nonneg)

theorem toll_paint_le (hX : X.Regular) (hp : ∀ i, (p.shape i).Regular) {R : ℝ} (hR : 0 ≤ R)
    (hr : ∀ i, (x i).InRange (-R) R) :
    (F.fee X).toll R (p.paint F x) ≤
      ↑(2 * R * ((∑ i, (p.shape i).energy) + X.mass * X.otherMass) : ℝ) := by
  refine (h.toll_le_proj p.partition hX hp (by linarith) (p.paint_range h hr)).trans ?_
  rw [mul_add, EReal.coe_add, Finset.mul_sum, ereal_coe_sum, ← two_mul]
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) le_rfl
  change (F.fee (p.shape i)).toll R ((p.proj F i).flag _) ≤ _
  rw [p.proj_paint h, ← h.fee_total (hp i)]
  exact static_toll_le _ (hr i)

theorem toll_clip_paint_le (hX : X.Regular) (hp : ∀ i, (p.shape i).Regular) {R : ℝ} (hR : 0 ≤ R)
    (x : p.pane → S.Flag A) :
    (F.fee X).toll R ((p.paint F x).clip (-R) R) ≤
      ↑(2 * R * ((∑ i, (p.shape i).energy) + X.mass * X.otherMass) : ℝ) := by
  rw [← p.paint_clip h]
  exact p.toll_paint_le h hX hp hR (fun i => Score.inRange_clip _ (by linarith))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel
