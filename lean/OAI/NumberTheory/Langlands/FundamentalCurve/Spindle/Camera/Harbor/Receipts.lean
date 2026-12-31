module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Matinee
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Spectator
public import OAI.NumberTheory.Langlands.MeterLimit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.FittedSet
import OAI.NumberTheory.Langlands.LimitOps
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Ink

/-!
# Ledger
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]

variable {D : Ac.{0}} [Abel D] [Measured D] [Tensor D]
namespace Camera.Harbor

open MeasureTheory.Langlands

variable {a : Camera U Λ H} {Z : D} (p : a.Harbor Z)

variable [LengthComplete D]
variable [Fintype Λ] [TopologicalSpace Λ] [DiscreteTopology Λ] [MeasurableSpace Λ] [BorelSpace Λ]
open _root_.MeasureTheory Reactor

variable (w)

lemma seat (c) :
    ∃ m, (p.gallery w c).IsMeterLimit (a.gauge w c) m ∧
      m.finiteMeasure = audience (⊤ : a.scorecard w c) := by
  apply RankLimit.exists_meterLimit_of_tendsto
  simp only [Real.toNNReal_one,one_smul]
  exact settles ⊤

def ledger : Ledger Λ Z where
  meter w c := (p.seat w c).choose

abbrev meter (c) := p.ledger.meter w c

lemma admitted (c) :
    (p.gallery w c).IsMeterLimit (a.gauge w c) (p.meter w c) :=
  (p.seat w c).choose_spec.1

lemma publicity : p.ledger.measure w = (a.publicEye w).toMeasure :=
  congrArg FiniteMeasure.toMeasure (p.seat w .one).choose_spec.2

variable {w} {c : Col}

abbrev Trial (c) (s : Set (LeafBox Λ w)) :=
  s ∈ continuityAlg (p.meter w c).measure

lemma admit_cell {s} (h : p.Trial c (w := w) s) :
    (p.meter w c).cell s = p.gallery w c (fun i => a.screenSet w c i s) :=
  ((p.admitted w c).cell_eq h.1 h.2).trans (congrArg _ (funext fun _ => gauge_cell h.1))

lemma admit_splits (x : a.scorecard w c) : (p.meter w c).Splits (p.gallery w c x) :=
  (p.admitted w c).splits (Eventually.of_forall fun _ => gauge_splits _)

open scoped RankMetric in
private lemma extended {E : Type} [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E]
    {L : Type} [Lattice L] [BoundedOrder L] [Ranked L] (m : Meter L E)
    (n : Measure E) [IsFiniteMeasure n] (k : L)
    (test : ∀ t ∈ continuityAlg m.measure, t ∈ continuityAlg n →
      n t = ENNReal.ofReal (rk (k ⊓ m.cell t)))
    {s} (h : MeasurableSet s) :
    n s = ENNReal.ofReal (rk (k ⊓ m.cell s)) := by
  let := Ranked.metricSpace L
  obtain ⟨u,g⟩ := fit_set (n + m.measure) h
  rw [← ofReal_measureReal (measure_ne_top n s)]
  refine tendsto_nhds_unique (ENNReal.tendsto_ofReal g.left.mass)
    ((ENNReal.tendsto_ofReal (continuous_rk.continuousAt.tendsto.comp
      (tendsto_const_nhds.inf_nhds g.right.cell))).congr ?_)
  intro i
  rw [ofReal_measureReal (measure_ne_top n _)]
  exact (test _ (g.right.continuity i) (g.left.continuity i)).symm

lemma share (x : a.scorecard w c) {s} (h : MeasurableSet s) :
    (audience x).toMeasure s = ENNReal.ofReal (rk (p.gallery w c x ⊓ (p.meter w c).cell s)) := by
  refine extended _ _ _ (fun t ht ht' => ?_) h
  rw [p.admit_cell ht, ← InfHomClass.map_inf]
  refine tendsto_nhds_unique (continuityAlg.tendsto (settles x) ht')
    ((ENNReal.tendsto_ofReal ((p.gallery w c).tendsto_rk _)).congr ?_)
  intro i
  rw [dry_apply _ ht.1,one_mul]; rfl

lemma share_eq {x y : a.scorecard w c} (h : p.gallery w c x = p.gallery w c y) :
    (audience x).toMeasure = (audience y).toMeasure :=
  Measure.ext fun _ hs => by rw [p.share _ hs,p.share _ hs,h]

lemma cal : p.ledger.Calibrated M.a a.τ where
  symm := a.fair.symm
  second w j := by
    rw [p.publicity]
    exact (viewership (⊤ : a.scorecard w .one) (a.pearl_g w j).glass).1
  mean_g w j := by
    rw [p.publicity]
    exact a.heard w (a.pearl_g w j).glass (a.g_zero w j)
  mean_T w j := by
    rw [p.publicity]
    exact a.heard w (a.pearl_T w a.τ j).glass (a.T_zero w j)
  dt w := by
    rw [p.publicity]
    let b := a.pearl_T w a.τ
    exact a.heard w (((b 0).piece (b 1)).sub (b 2).sq) (a.T_det w)
  cov w j l := by
    rw [p.publicity]
    exact a.heard w ((a.pearl_g w j).piece (a.pearl_T w a.τ l)) (a.cov w j l)

end Camera.Harbor

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
