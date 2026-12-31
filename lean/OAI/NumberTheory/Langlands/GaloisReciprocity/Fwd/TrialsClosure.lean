module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.TrialsAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Trials.Assemble
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Trials.Force
import OAI.NumberTheory.Langlands.MeterBiscore

/-!
# Strip realization and calibrated trial tape

The signed readings provide meter coordinates (biscores). Gram identities
give commutation, hence a joint reading and a *common* grid. Apply the
forcing lemma to read off Gaussian laws on that grid.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

namespace Trials

open Samples

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {X Y : Strip L} {ρ : ℂ}

def sheet (hx : Standard X) : Meter L Raw :=
  Meter.pi (fun i => (gauge hx i).meter) (fun i j => (Biscore.meter_commute ..).mpr (gauge_comm hx i j))

theorem sheet_joint (hx : Standard X) (hy : Standard Y) (hc : Coupling ρ X Y) :
    (sheet hx).Joint (sheet hy) := by
  apply Meter.Commute.joint
  refine Meter.commute_pi_iff.mpr fun i => Meter.Commute.symm ?_
  refine Meter.commute_pi_iff.mpr fun j => Meter.Commute.symm ?_
  rw [sheet, sheet, Meter.marginal_pi, Meter.marginal_pi, Biscore.meter_commute]
  exact gauge_cross hx hy hc i j

variable {Ω : Type} [MeasurableSpace Ω]

theorem read_signs {hx : Standard X} {p : Meter L Ω} {x : Ω → Raw}
    (h : p.Read (sheet hx) x) :
    Signs p.grid X x := by
  intro i b
  have k := h.marginal i
  rw [sheet, Meter.marginal_pi] at k
  cases b
  · have hr := k.realizes
    rw [Biscore.score_meter] at hr
    simp only [sign, one_mul]
    exact hr
  · have hr := k.realizes_neg
    rw [Biscore.negScore_meter] at hr
    simp only [sign, neg_mul, one_mul]
    exact hr


theorem norm_eq (h : 0 < rk (⊤ : L)) (p : Meter L Ω) :
    p.law = ENNReal.ofReal ((rk (⊤ : L))⁻¹) • p.grid.law := by
  rw [Meter.law, Meter.measure_univ, rk_bot, sub_zero, ENNReal.ofReal_inv_of_pos h]
  rfl

theorem sheet_law (hx : Standard X) : (sheet hx).law = iid Index 2 := by
  let p := sheet hx
  let μ : Measure (Meter.Sample Raw) := p.law
  have : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure p.law)
  have h := (read_signs p.read_self).iid (μ := μ) (norm_eq (rank_pos hx) p) hx measurable_id
  exact (Measure.map_id (μ := p.law)).symm.trans h.map_eq

theorem sheet_cell (hx : Standard X) (i b t) :
    (sheet hx).cell (ray i b t) = (X i b).ge t := by
  rw [← (sheet hx).cut_grid (ray_meas i b t)]
  exact ((read_signs (sheet hx).read_self) i b).cut_ge t


theorem sheet_mixed (hx : Standard X) (hy : Standard Y) (hc : Coupling ρ X Y) (hb : ‖ρ‖ ≤ 1) :
    Mixed ((sheet hx).prod (sheet hy)).law Prod.fst Prod.snd ρ := by
  have h := sheet_joint hx hy hc
  let p := (sheet hx).prod (sheet hy)
  let μ : Measure (Meter.Sample (Raw × Raw)) := p.law
  have : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure p.law)
  exact (read_signs h.left).mixed (μ := μ) (norm_eq (rank_pos hx) p)
    (read_signs h.right) hx hy hc hb measurable_fst measurable_snd

theorem sheet_stamp {a : L} {X : IntervalStrip a} (hx : Standard X) :
    Stamp X (sheet hx).loose where
  carrier := Meter.carrier_loose _
  law := sheet_law hx
  cell i b t := congrArg RankIcc.val (sheet_cell hx i b t)

theorem stamp_result : StampResult where
  one hx := ⟨_, sheet_stamp hx⟩
  two hx hy hc hb := by
    have h := sheet_joint hx hy hc
    refine ⟨((sheet hx).prod (sheet hy)).loose, ?_, ?_, sheet_mixed hx hy hc hb⟩
    · rw [← Meter.loose_fst, h.fst_prod]
      exact sheet_stamp hx
    · rw [← Meter.loose_snd, h.snd_prod]
      exact sheet_stamp hy

end Trials

public theorem trials_result : TrialsResult :=
  Trials.assemble Trials.stamp_result

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
