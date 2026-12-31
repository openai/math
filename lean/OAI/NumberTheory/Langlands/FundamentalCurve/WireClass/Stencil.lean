module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.Facsimile
public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Glimmer
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.StageClear
import OAI.NumberTheory.Langlands.SatArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat

/-! # Page answers as actual specialization -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WireClass

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} [R.NeutralTensor] (W : WireClass R) (U : R.wires.Sub)

theorem answer_sp (x : W.space U) (a : W.book U) :
    (W.quill U).answer x a = x.rep.sp (W.desk U a) (W.pageCut U a) := by
  rw [PointFunctor.sp,(W.page_sat U a).sat_eq,x.rep.rightExact.sub_range]
  rfl

variable {W U}

theorem Body.face_sp (h : W.Body U) (x : W.space U) (a : W.book U)
    (v : Sb ((W.quill U).P a)) :
    (W.quill U).face x a v =
      x.spGap (W.desk U a) (W.pageCut U a) (W.mark U v) := by
  rw [Quill.face,answer_sp]
  have e := x.rep.gap_sp (W.rational_page U a) (h.clear_mark v).asRat
  erw [sp_mark,x.rep_point] at e
  exact e

theorem Body.rings_of_returns [ClearAPI] (h : W.Body U) (x : W.space U)
    (g : ∀ a, ∃ v, (W.quill U).answer x a = ((W.quill U).film x).sub v) :
    W.Rings U x := by
  refine h.rings_iff.mpr (h.valid.clear ?_)
  intro X Y hr
  let Z := (W.board U X).sat Y
  let a := (W.quill U).spell X _ Z.incl (Z.satMono_incl hr.isSat.2)
  obtain ⟨v,e⟩ := g a
  refine ⟨W.mark U v,h.clear_mark v,?_⟩
  erw [sp_mark, PointFunctor.sp]
  exact e

variable {G : Type} [Group G] [TopologicalSpace G] {D : R.wires.SubRightAct G}
    (h : W.Spin D)

include h

private theorem rotate_mark (z : G) {X} (v : Sb X) :
    W.rotate D z (W.mark D.sub v) = W.mark D.sub v := by
  apply (W.display _).injective
  rw [h.turns,W.show_mark]
  exact D.eval_fix_clear z (X := W.toN _) (W.clear_glyph _)

theorem Spin.steady (a : W.book D.sub) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ z in 𝓝 (1 : G), ∀ x v,
      (W.quill D.sub).face x a v ≤ (W.quill D.sub).face (h.act z x) a v + ε := by
  let Y := W.pageCut D.sub a
  have t := (h.continuous_rotate Y).tendsto 1
  rw [h.rotate_one] at t
  filter_upwards [t.eventually (Metric.ball_mem_nhds _ he)] with z hz x v
  let Z := W.rotate D z Y
  rw [h.face_sp,h.face_sp]
  have e : (h.act z x).spGap _ Y (W.mark _ v) = x.spGap _ Z (W.mark _ v) := by
    erw [(W.turn D z).spGap_cut (h.ranked z) x (h.see _) (h.see _)]
    exact congrArg (x.spGap _ Z) (rotate_mark h z v)
  rw [e,add_comm]
  exact (x.spGap_triangle _ Y Z _).trans (add_le_add
    ((x.spGap_le_dist ..).trans ((dist_comm Y Z).trans_lt hz).le) le_rfl)

end OAI.NumberTheory.Langlands.FundamentalCurve.WireClass
