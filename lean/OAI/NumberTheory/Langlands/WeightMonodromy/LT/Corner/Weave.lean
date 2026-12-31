module

public import OAI.NumberTheory.Langlands.RelA.Conveys
public import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.MixOps
import OAI.NumberTheory.Langlands.RelA.Distance
import OAI.NumberTheory.Langlands.Score.Crossing
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Tactic.LinearCombination

/-!
# Approximate splitting with bounded scores

Used for propagation, for example via `Fold` and `Slice`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Corner

open Real
open scoped Ac

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
variable {X Y : C}
variable {b δ t : ℝ}

/-- Scores on subobjects. -/
abbrev Flag (X : C) := Score2 (Sb X)

/-- A bounded score. -/
def Band (b : ℝ) (x : Flag X) : Prop := x.InRange (-b) b

namespace Band
variable {x y : Flag X}

theorem constant {a} (h : -b ≤ a) (h' : a ≤ b) :
    Band b (Score2.constant a : Flag X) :=
  ⟨Score.constant_mono h, Score.constant_mono h'⟩

theorem zero (hb : 0 ≤ b) : Band b (0 : Flag X) :=
  constant (neg_nonpos.mpr hb) hb

theorem mono (h : Band b x) (he : b ≤ δ) : Band δ x :=
  ⟨(Score.constant_mono (neg_le_neg he)).trans h.1, h.2.trans (Score.constant_mono he)⟩

theorem inter (h : Band b x) (g : Band b y) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Band b (interp x y t) := by
  have hs (f : Score (Sb X)) : f.scale (1-t) + f.scale t = f := by
    rw [← Score.scale_add _ (sub_nonneg.mpr ht') ht, sub_add_cancel, Score.scale_one]
  rw [Score2.interp_eq _ _ ht ht']
  exact ⟨(hs _).symm.le.trans (add_le_add (Score.scale_mono h.1 _) (Score.scale_mono g.1 _)),
    (add_le_add (Score.scale_mono h.2 _) (Score.scale_mono g.2 _)).trans (hs _).le⟩

theorem dil (h : Band b x) (ht : 0 ≤ t) :
    Band (t*b) (dilate t x) := by
  have hs (a : ℝ) :
      (Score.constant a).scale t = (Score.constant (t*a) : Score (Sb X)) :=
    let g := (Score.constant a : Score (Sb X)).grid
    ((g.realizes_constant a).scale ht).eq_of (g.realizes_constant _) fun _ => rfl
  rw [Score2.dilate_eq]
  exact ⟨(by rw [← mul_neg, ← hs]; exact Score.scale_mono h.1 _),
    (Score.scale_mono h.2 _).trans (hs _).le⟩

theorem diam (h : Band b x) (g : Band b y) (hb : 0 ≤ b) (hX : len C X ≤ 16) :
    dist x y ≤ 16*b := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ 8*b^2*16 := by
      apply Score.d2_sq_le_of_ge_rdist hb (by norm_num) h g
      intros
      rw [rdist_eq]
      refine sub_le_self _ (rk_nonneg _) |>.trans (rk_mono le_top |>.trans ?_)
      rwa [Sb.rk_top]
    _ ≤ _ := by linear_combination 128 * sq_nonneg b

end Band

/-- Push with clipping at fixed amplitude. -/
def send (b : ℝ) (R : RelA X Y) (x : Flag X) : Flag Y :=
  R.pushScore b x

variable {R : RelA X Y} {x y : Flag X}

theorem send_band (hb : 0 ≤ b) (R : RelA X Y) (x : Flag X) : Band b (send b R x) :=
  R.inRange_pushScore _ hb

theorem send_dist (b) (R : RelA X Y) (x y : Flag X) :
    dist (send b R x) (send b R y) ≤ dist x y :=
  R.dist_pushScore ..


theorem send_seq (b) {Z : C} (R : RelA X Y) (S : RelA Y Z) (x : Flag X) :
    send b S (send b R x) = send b (R ≫ᵣ S) x := by
  rw [send, send, send, RelA.pushScore_pushScore_of_le _ _ _ le_rfl]

/-- Common clipping and defect bounds. -/
structure Fine (b δ : ℝ) (R : RelA X Y) : Prop where
  b_nonneg : 0 ≤ b
  d_nonneg : 0 ≤ δ
  defect : R.defect (len C) ≤ δ^2

theorem four (hb : 0 ≤ b) (hd : 0 ≤ δ) {a d : ℝ} (h : a^2 ≤ 8*b^2*d) (hd' : d ≤ δ^2) :
    a ≤ 4*b*δ := by
  apply le_of_sq_le_sq _ (by positivity)
  linear_combination h + 8*b^2 * hd' + 8 * sq_nonneg (b*δ)

theorem send_change (hb : 0 ≤ b) (hd : 0 ≤ δ) {S : RelA X Y}
    (h : R.dist₁ (len C) S ≤ δ^2) (x : Flag X) :
    dist (send b R x) (send b S x) ≤ 4*b*δ := by
  refine four hb hd ?_ h
  simpa only [send, dist_self, zero_pow (by decide : 2 ≠ 0), zero_add] using
    R.dist_sq_pushScore S hb x x

namespace Fine

omit [LengthComplete C] in
theorem flip (h : Fine b δ R) : Fine b δ R.flip :=
  ⟨h.1, h.2, by rw [RelA.defect_flip]; exact h.3⟩

theorem back (h : Fine b δ R) (hx : Band b x) :
    dist (send b R.flip (send b R x)) x ≤ 4*b*δ :=
  four h.1 h.2 ((R.conveys_pushScore hx).flip.dist_sq_pushScore h.1 hx) h.3

theorem zero (h : Fine b δ R) :
    dist (send b R 0) 0 ≤ 4*b*δ :=
  four h.1 h.2 (R.conveys_zero.dist_sq_pushScore h.1 (Band.zero h.1)) h.3

theorem sq (h : Fine b δ R) (hx : Band b x) (hy : Band b y) :
    dist x y^2 - dist (send b R x) (send b R y)^2 ≤ (4*b*δ)^2 := by
  apply sub_le_iff_le_add'.mpr
  refine ((R.conveys_pushScore hx).flip.dist_sq_le (R.conveys_pushScore hy).flip h.1 hx hy).trans ?_
  apply add_le_add le_rfl
  linear_combination 16*b^2 * h.3

theorem inter (h : Fine b δ R) (hx : Band b x) (hy : Band b y)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dist (send b R (interp x y t)) (interp (send b R x) (send b R y) t) ≤ 4*b*δ := by
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by norm_num) h.1) h.2)
  refine (dist_interp_sq_le_of_le (d := dist x y) ht ht'
    ((send_dist ..).trans (dist_interp_left x y ht ht').le)
    ((send_dist ..).trans (dist_interp_right x y ht ht').le)).trans ?_
  exact (mul_le_mul_of_nonneg_left (h.sq hx hy) (mul_nonneg ht (sub_nonneg.mpr ht'))).trans
    (mul_le_of_le_one_left (sq_nonneg _) ((mul_le_of_le_one_left (by linarith) ht').trans (by linarith)))

end Fine

variable {I : Type} {L : Layout X I} {u v : Flag L.obj} {e f : ℝ}

/-- An approximate representative on the split object of a layout. -/
structure Matches (b : ℝ) (L : Layout X I) (x : Flag X) (u : Flag L.obj) (e : ℝ) : Prop where
  band : Band b u
  stable : L.split.StableScore u
  fee : dist (send b L.pack u) x ≤ e

/-- Cost of achieving a split approximation. -/
def cost (b : ℝ) (L : Layout X I) (x : Flag X) : ℝ :=
  Metric.infDist x (send b L.pack '' {u | Band b u ∧ L.split.StableScore u})

theorem cost_nonneg (b : ℝ) (L : Layout X I) (x : Flag X) : 0 ≤ cost b L x :=
  Metric.infDist_nonneg

theorem stable_zero (S : Split X I) : S.StableScore 0 := by
  intro t
  change S.Stable ((Score.constant 0).ge t)
  rw [Score.ge_constant]
  split
  · exact S.stable_top
  · exact S.stable_bot

theorem get (hb : 0 ≤ b) (L : Layout X I) (x : Flag X) (he : 0 < e) :
    ∃ u, Matches b L x u (cost b L x + e) := by
  have hs : (send b L.pack '' {u | Band b u ∧ L.split.StableScore u}).Nonempty :=
    ⟨_, 0, ⟨Band.zero hb, stable_zero _⟩, rfl⟩
  obtain ⟨_, ⟨u, ⟨h, g⟩, rfl⟩, hd⟩ :=
    (Metric.infDist_lt_iff hs).mp (lt_add_of_pos_right (cost b L x) he)
  exact ⟨u, h, g, (dist_comm ..).le.trans hd.le⟩

namespace Matches

theorem zero (l : Fine b δ L.pack) : Matches b L 0 0 (4*b*δ) :=
  ⟨Band.zero l.1, stable_zero _, l.zero⟩

theorem bound (h : Matches b L x u e) : cost b L x ≤ e :=
  le_trans (Metric.infDist_le_dist_of_mem (y := send b L.pack u) ⟨u, ⟨h.1, h.2⟩, rfl⟩)
    ((dist_comm ..).le.trans h.3)

theorem nonneg (h : Matches b L x u e) : 0 ≤ e :=
  dist_nonneg.trans h.3

theorem mono (h : Matches b L x u e) (he : e ≤ f) : Matches b L x u f :=
  ⟨h.1, h.2, h.3.trans he⟩

theorem move (h : Matches b L x u e) (he : e + dist x y ≤ f) : Matches b L y u f :=
  ⟨h.1, h.2, (dist_triangle ..).trans ((add_le_add h.3 le_rfl).trans he)⟩

theorem inter [Finite I] (l : Fine b δ L.pack) (h : Matches b L x u e)
    (g : Matches b L y v f) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Matches b L (interp x y t) (interp u v t) (4*b*δ + ((1-t)*e + t*f)) := by
  refine ⟨h.1.inter g.1 ht ht', ?_, (dist_triangle ..).trans
    (add_le_add (l.inter h.1 g.1 ht ht') ((dist_interp_interp_le _ _ _ _ ht ht').trans
      (add_le_add (mul_le_mul_of_nonneg_left h.3 (sub_nonneg.mpr ht'))
        (mul_le_mul_of_nonneg_left g.3 ht))))⟩
  rw [Score2.interp_eq _ _ ht ht']
  exact (h.2.scale _).add (g.2.scale _)

theorem dist_le (l : Fine b δ L.pack) (h : Matches b L x u e) (g : Matches b L y v f) :
    dist u v ≤ dist x y + (e+f) + 8*b*δ := by
  let a := send b L.pack u
  let c := send b L.pack v
  have d : dist a c ≤ dist x y + (e+f) := by
    have h₁ : dist a x ≤ e := h.3
    have h₂ : dist y c ≤ f := (dist_comm ..).le.trans g.3
    linarith only [dist_triangle a x c, dist_triangle x y c, h₁, h₂]
  refine (dist_triangle _ (send b L.pack.flip a) _).trans ?_
  rw [dist_comm u]
  refine (add_le_add (l.back h.1) ((dist_triangle ..).trans
    (add_le_add ((send_dist _ _ a c).trans d) (l.back g.1)))).trans ?_
  exact le_of_eq (by ring)

end Matches

theorem cost_move (hb : 0 ≤ b) (L : Layout X I) (x y : Flag X) :
    cost b L x ≤ cost b L y + dist y x := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨u, h⟩ := get hb L y hε
  exact (h.move (le_of_eq (by ring))).bound

theorem cost_inter [Finite I] (l : Fine b δ L.pack) (x y : Flag X)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    cost b L (interp x y t) ≤ (1-t)*cost b L x + t*cost b L y + 4*b*δ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨u, h⟩ := get l.1 L x hε
  obtain ⟨v, g⟩ := get l.1 L y hε
  exact (h.inter l g ht ht').bound.trans (le_of_eq (by ring))

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Corner
