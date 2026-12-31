module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Ignition
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Potential
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Good.DeckOps

import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Shifting a table by a constant
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue

open ArithmeticIntersections GaloisReciprocity _root_.MeasureTheory Filter OrderDual

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
  {P : k.Peeler} {F : Surface K S} {D : LowDeck k b F}

open Arith Seat
open scoped Topology NNReal

variable {A : Alphabet} {T : Twist b A} {X Y : Shape K}

def stretch (n : ℝ≥0) (X : Shape K) : Shape K :=
  ⟨X.side, n • X.thick⟩

theorem mass_stretch (n : ℝ≥0) (X : Shape K) : (stretch n X).mass = n * X.mass :=
  X.side.mass_smul _ _

theorem payload_stretch (n : ℝ≥0) (hp : Payload K X.thick Y.thick) :
    Payload K (stretch n X).thick Y.thick :=
  ⟨hp.regular, hp.off.mono (fun _ h ↦ h.imp_left (fun e ↦ by simp [stretch, e]))⟩

variable {ι : Type} [Fintype ι]

def Grid.expand (U : Grid X ι) (he : K.BasicEnergy) (n : ℝ≥0) :
    Grid (stretch n X) ι where
  piece i := stretch n (U.piece i)
  regular := he.regular_smul _ U.regular
  piece_regular i := he.regular_smul _ (U.piece_regular i)
  part := by
    refine Shape.partition_of_apart U.part.side (fun i j h ↦ ?_) ?_
    · exact (U.part.apart h).mono (fun _ a ↦ a.imp
        (fun e ↦ by simp [stretch, e]) (fun e ↦ by simp [stretch, e]))
    · exact U.part.ae.mono (fun _ e ↦ by simp [stretch, e, Finset.mul_sum])

/-- Affine shift of a depth d. The new shape is stretched by n.
Thus we divide by n so that, in original units,
new depth = d + m. -/
def deepen (n : ℝ≥0) (m : ℝ) (d : S.Flag A) : S.Flag A :=
  (d.addConst m).scale (n:ℝ)⁻¹

variable {n : ℝ≥0} {m : ℝ}

theorem deepen_ge (hn : 0 < (n:ℝ)) (m) (d : S.Flag A) (t) :
    (deepen n m d).ge t = d.ge (t * n - m) := by
  rw [deepen, Score2.toScore_scale, Score.ge_scale _ (inv_pos.mpr hn), div_inv_eq_mul,
    Score2.toScore_addConst, Score.ge_addConst]

theorem deepen_range (hn : 0 < (n:ℝ)) (hm : 0 ≤ m) (hle : 1 + m ≤ n)
    {d : S.Flag A} (hd : d.InRange 0 1) :
    (deepen n m d).InRange 0 1 := by
  apply ((hd.addConst m).scale (inv_pos.mpr hn).le).mono
  · positivity
  · exact (inv_mul_le_one₀ hn).mpr hle

theorem deepen_mean (hn : 0 < (n:ℝ)) (m) (d : S.Flag A) :
    (n:ℝ) * (deepen n m d).mean = d.mean + m := by
  rw [deepen, Score2.toScore_scale, Score.mean_scale _ (inv_pos.mpr hn).le,
    mul_inv_cancel_left₀ hn.ne', Score2.toScore_addConst, Score.addConst_eq_add,
    Score.mean_add d.l2.l1 (Score.bounded_constant _).l2.l1, Score.mean_constant,
    S.rk_top, S.rank_eq, one_mul]

private theorem geometry (hY : Y.Starts X) (hm : 0 ≤ m)
    {t : ℝ} (ht : t * (n:ℝ) - m ≤ 1) :
    ∀ᵐ z ∂K.κ, ((stretch n Y).head t).thick z ≤
      (m.toNNReal • X.thick : Profile K.G) z + (Y.head (t * n - m)).thick z := by
  have h : max (min t 1) 0 * n ≤ m + max (t * (n:ℝ) - m) 0 := by
    rcases le_total (min t 1) 0 with e|e
    · rw [max_eq_right e, zero_mul]
      exact add_nonneg hm (le_max_right ..)
    · rw [max_eq_left e]
      exact (mul_le_mul_of_nonneg_right (min_le_left ..) n.coe_nonneg).trans
        (sub_le_iff_le_add'.mp (le_max_left ..))
  filter_upwards [hY] with z e
  simp only [Shape.thick_head, stretch, Profile.smul_apply, Real.coe_toNNReal _ hm,
    min_eq_left ht]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h (Y.thick.nonneg z)).trans ?_
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left e hm) le_rfl

/-- Staircase rank rule. -/
def StairLaw (F : Surface K S) : Prop :=
  ∀ (X : Shape K) {A} (d : S.Flag A), d.InRange 0 1 →
    rk (Surface.stair F X d) = (F.slot X).rank * d.mean

namespace Stage

variable (g : Stage P D) (hl : StairLaw F)
include g hl

theorem table_moment (T : Twist b A) (hx : X.side = .high) (U : Grid X ι) (d : ι → S.Flag A)
    (hd : ∀ i, (d i).InRange 0 1) :
    (k.occ T.bundle X.thick (D.read (U.table F d))).moment =
      ∑ i, (U.piece i).mass * (d i).mean := by
  rw [g.moment T _ hx, (g.slot.split U.part).rk_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [U.proj_table g.slot, hl _ _ (hd i), ← mul_assoc, U.part.mass_mul_weight,
    ← mul_assoc, g.slot.mul_slot_rank]

variable (hx : X.side = .high) (U : Grid X ι) (d : ι → S.Flag A)
  (hd : ∀ i, (d i).InRange 0 1)
  (hn : 0 < (n:ℝ)) (hm : 0 ≤ m) (hle : 1 + m ≤ n)
include hx hd hn hm hle

theorem deepen_moment (T : Twist b A) :
    (k.occ T.bundle (stretch n X).thick (D.read
      ((U.expand g.energy n).table F (fun i ↦ deepen n m (d i))))).moment =
    (k.occ T.bundle X.thick (D.read (U.table F d))).moment + m * X.mass := by
  rw [g.table_moment hl T (show (stretch n X).side = _ from hx) _ _
      (fun i ↦ deepen_range hn hm hle (hd i)),
    g.table_moment hl T hx U d hd, U.part.mass_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  dsimp only [Grid.expand]
  rw [mass_stretch, mul_comm (n:ℝ), mul_assoc, deepen_mean hn, mul_add, mul_comm m]

variable [Ambient R] [Full R] [Trimmed R] [PeelAPI] [ResponseAPI]

theorem deepen_answer (h : Ready T) (hp : Payload K X.thick Y.thick) (t : ℝ) :
    (answer D T ((U.expand g.energy n).table F (fun i ↦ deepen n m (d i))) Y).ge
      (t + m * X.mass) =
    (answer D T (U.table F d) Y).ge t := by
  obtain ⟨w, hw⟩ := exists_gt Y.thick.mass
  have hmom : (m.toNNReal • X.thick : Profile K.G).moment = m * X.mass := by
    rw [← Side.mass_high, Side.mass_smul, Side.mass_high, moment_high hx,
      Real.coe_toNNReal _ hm]
  have h0 := g.ignite h U d
  have h1 := g.ignite h (U.expand g.energy n) (fun i ↦ deepen n m (d i))
  have hp' := payload_stretch n hp
  rw [← g.deck.read_apply_inj g.slot hw, h0.answers hp _ hw, h1.answers hp' _ hw, ← hmom]
  refine (h0.signal.shift h1.drive (g.energy.regular_smul _ U.regular) ?_ ?_ t).2 hp hp' w hw
  · filter_upwards [eventually_gt_atTop X.thick.mass,
      eventually_gt_atTop (stretch n X).thick.mass] with e he he'
    intro r hr
    refine g.table_carries T he (he'.trans_le (sub_nonneg.mp
      ((Side.low.mass_nonneg _).trans hr))) hr _ _ _ _ (fun i s ↦ ?_)
    rw [deepen_ge hn]
    rcases le_or_gt (s * (n:ℝ) - m) 1 with hs|hs
    · exact .inr ⟨_, rfl, geometry (U.part.mask i).starts hm hs⟩
    · exact .inl ((hd i).ge_eq_bot hs)
  · rw [hmom, rank_bundle, one_mul, g.deepen_moment hl hx U d hd hn hm hle]

end Stage
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue
