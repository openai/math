module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill.Bridge
public import OAI.NumberTheory.Langlands.InvoiceWatch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.TensorOverlap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Stability

/-!
# Compact invoice via a rank-reading lens
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill

open Level ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  {L : T.Level}

structure Lens (χ : L.CompactPt) (d : ℝ) (w : Watch B.R) : Prop where
  read (N) : w.read N = χ.eval.trace N d
  scale : w.scale = d
  strict {X Y : B.R.NG} {f : Mor X Y} (hf : L.wires.score.Strict f) :
    (B.R.ofNG X).StrictAt (B.R.ofNG Y) w.read (B.R.ng.map f)
  rank {X Y : B.R.NG} {f : Mor X Y} (hf : L.wires.score.Strict f) :
    (B.R.ofNG X).obsRank (B.R.ofNG Y) w.read (B.R.ng.map f) =
    d * L.wires.score.q χ.pt d f

def HasLens (L : T.Level) : Prop :=
  ∀ (χ : L.CompactPt) (d : ℝ), 0 ≤ d → ∃ w, Lens χ d w

variable [L.wires.Laws] {χ : L.CompactPt} {d : ℝ} {w : Watch B.R}

lemma Lens.steady (h : Lens χ d w)
    {X Y : B.R.NG} {f : Mor X Y} {r : ℝ} (hf : L.wires.score.Steady r f) :
    (B.R.ofNG X).obsRank (B.R.ofNG Y) w.read (B.R.ng.map f) =
    w.scale * (len B.R.G).rk (B.R.ng.map f) := by
  rw [h.rank hf.strict, hf.q, h.scale, ← hf.rank]
  rfl

lemma compact_of_lens [B.R.IsDense] [B.R.TraceKit]
    [RankQuotients.{0}] [EvalRank]
    (good : ∀ v, (B.compact v).canSpec.Good) (rat : ∀ v, (B.compact v).canSpec.Rat)
    (watches : HasLens L) :
    CompactInvoice L := by
  intro q m A C X Y i p h χ d hd
  obtain ⟨w, hw⟩ := watches χ d hd
  let hi := h.into.firm
  let hp := h.onto.firm
  have si := hw.strict hi.strict
  have sp := hw.strict hp.strict
  have a := w.invoice si sp (hw.steady hi) (hw.steady hp)
  rw [← B.R.ng.map_seq, hw.rank hp.strict, hp.q,
    hw.rank (hi.strict.seq hp.strict), hw.read] at a
  rw [← mul_sub] at a
  have ov : OverlapRecord (B.R.ofNG m.wire)
      (B.R.ng.map i).range (B.R.ng.map p).ker
      (((B.R.ofNG m.wire).sat (B.R.ng.map i).range) ⊔
       ((B.R.ofNG m.wire).sat (B.R.ng.map p).ker)).quot :=
    ⟨Watch.range_rat si.rat, sp.rat.ker, ⟨IsoA.refl _⟩⟩
  refine a.trans ((ov.trace χ.eval (rat _) d).trans ?_)
  erw [h.into.image, h.onto.ker]
  rw [Place.Eval.overlap_comm]
  let := good χ.label
  exact χ.eval.overlap_tensor_top (rat _) d (m.t.T m.w) (B.R.ofNG m.V)
    (m.l.kernel _ _) (m.l.kernel _ _)
