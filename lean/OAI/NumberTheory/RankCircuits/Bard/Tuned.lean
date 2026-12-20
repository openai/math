module
public import OAI.NumberTheory.RankCircuits.Harp.Metronome
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Bard.Gate
public import OAI.NumberTheory.RankCircuits.Carillon.Sound
public import OAI.NumberTheory.RankCircuits.Harp.Tie
public import OAI.NumberTheory.RankCircuits.Harp.Beat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open Sync Harp

theorem harp_padded {u : HGL Marker ℝ} (h : Turn u) :
    htrans (hm (wide u)) * hm (wide u) = (1 : Gram) := by
  have e : htrans (hm (wide u)) = hm (wide u)⁻¹ := by
    rw [← wide_inv]
    apply HMatrix.ext
    intro i j
    rcases col_cases i with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
      rcases col_cases j with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
        simp [wide]
    · unfold Turn at h; rw [← h]; simp
    · standardize; simp [Matrix.one_apply,eq_comm]
  rw [e, ← hm_mul,inv_mul_cancel]
  standardize; rfl

namespace Archive

open Arena Dynamo Harp
variable (z : Archive) [z.Ukulele]

variable {r : Row} {t : ℝˢ} {X : z.Z.Pt}

variable {z}

theorem Recital.inTune [z.PitchEngine] (a : z.Recital gS r t X) :
    z.harp.InTune r t X where
  trace := a.trace
  mod hx := (a.costs_ax hx).mod
  scale hx hc := a.ax_scale hx hc
  para hx hy := a.ax_para hx hy

-- Play records are literal here (defeq Bell).
theorem StageRow.resonant [z.RichHarp] (s : z.StageRow r t X) :
    z.harp.Resonant
      { toFun := z.motion, map_one' := z.motion_one, map_mul' := z.motion_mul } r t X where
  tune := s.recital.inTune
  after a := ⟨(s.recital.carry a a.mild.1).trace,s.recital.ax_motion a a.mild.1,s.pen_motion a,
    (s.recital.carry a a.mild.1).timed⟩
  turn a h := s.recital.sum_motion a a.mild.1 (harp_padded h)
  turnClose a _ hx near :=
    (s.recital.ax_near (s.recital.carry a a.mild.1) near hx).symm

theorem harp_tuned (z : Archive) [z.Ukulele] [z.RichHarp] [z.Printer] [z.Weld] :
    z.harp.Tuned
      { toFun := z.motion, map_one' := z.motion_one, map_mul' := z.motion_mul } z.seed :=
  fun h u => (Fired.stageRow h u).resonant

end Archive
end OAI.NumberTheory.RankCircuits
