module

public import OAI.NumberTheory.Langlands.Answers
import OAI.NumberTheory.Langlands.FundamentalCurve.Sp
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.StageClear
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.SatArrow
import OAI.NumberTheory.Langlands.ArrowBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Glyphs

A subobject on a wire has a glyph as a predicate (the corresponding clear cut).
Its incarnations in measured tensor categories, in particular after any point,
are compatible with the deck.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WireClass

open ArithmeticIntersections Arith WireSys
open scoped Ac

variable {R : Arith} [R.NeutralTensor] (W : WireClass R) (U : R.wires.Sub)

abbrev glyph {X : W.N} (V : Sb X) : (W.ofN X).Cut :=
  (R.nGen.map (W.toN.map V.incl)).range

abbrev mark {X : W.N} (V : Sb X) : (W.board U X).Cut :=
  ((W.board U V.obj).map (W.board U X) (W.boardMap U V.incl)).range

variable {X : W.N}

omit [R.NeutralTensor] in
theorem clear_glyph (V : Sb X) : (W.ofN X).Clear (W.glyph V) := by
  have e := W.send_clear V.incl (W.top_clear _)
  rw [glyph, ← Mor.push_top]
  exact e

theorem show_mark (V : Sb X) : W.showCut U (W.mark U V) = W.glyph V := by
  rw [← W.frame_cut]
  exact ((W.deck U).realize.frame_arrow V.incl).range


omit [R.NeutralTensor] in
theorem glyph_injective : Function.Injective (W.glyph (X := X)) := by
  exact (W.faithful.seq R.faithful_nGen).sub_injective

theorem isSat_mark (V : Sb X) :
    (W.board U X).IsSat (W.mark U V) (W.boardMap U V.incl).range := by
  have : IsBundle ((W.deck U).wires V.quot) := (W.board U V.quot).isBundle
  exact ⟨Bundle.fiber_range _ _ _, ((W.deck U).exact_wires V.short).satMono.bundle⟩

theorem sp_mark (P : PointFunctor (W.deck U).H) (V : Sb X) :
    P.sp (W.board U X) (W.mark U V) = (((W.deck U).wires.seq P.F).toAF.sub V) := by
  rw [PointFunctor.sp, (W.isSat_mark U V).sat_eq, P.rightExact.sub_range]
  rfl

namespace Body

variable {W U} (h : W.Body U)
include h

theorem clear_mark (V : Sb X) : (W.board U X).Clear (W.mark U V) :=
  (h.clear_iff _).mp (by rw [show_mark]; exact W.clear_glyph _)

theorem exists_mark {v} (c : (W.board U X).Clear v) : ∃ V, W.mark U V = v :=
  h.valid.clearTarget.closed _ _ c

theorem exists_glyph {q} (c : (W.ofN X).Clear q) : ∃ V, W.glyph V = q := by
  obtain ⟨V,e⟩ := h.exists_mark (h.clear_own c)
  exact ⟨V, by rw [← W.show_mark U, e, h.show_own (W.clear_has U c)]⟩

theorem own_glyph (V : Sb X) : W.own U (W.glyph V) = W.mark U V := by
  rw [← W.show_mark U, h.own_show]


theorem echo_mark (P : PointFunctor (W.deck U).H) {u} (r : (W.board U X).Rational u)
    (V : Sb X) :
    P.point.Echo (W.board U X) u (W.mark U V) ↔
      P.sp (W.board U X) u = (((W.deck U).wires.seq P.F).toAF.sub V) := by
  have c := h.clear_mark V
  rw [← W.sp_mark U, ← dist_eq_zero, P.dist_sp r c.asRat]
  exact ⟨fun e => e.zero, fun z => ⟨c,z⟩⟩

end Body

/-- Canonicity: the answer to a wire code is the glyph exactly of the wire
subobject mapped to its specialization. There is exactly one such subobject,
independently of representative. -/
def Canonical : Prop :=
  ∀ (x : W.space U), (W.deck U).Clear x →
  ∀ (X : W.N) (u : (W.board U X).Cut), (W.board U X).Rational u →
    (∃! V : Sb X, W.glyph V = (W.deck U).wsp x (W.showCut U u)) ∧
    ∀ P : PointFunctor (W.deck U).H, P.point = x → ∀ V : Sb X,
      P.sp (W.board U X) u = (((W.deck U).wires.seq P.F).toAF.sub V) ↔
      W.glyph V = (W.deck U).wsp x (W.showCut U u)

variable {W U}


theorem Body.canonical (h : W.Body U) : W.Canonical U := by
  intro x c X u r
  have a := h.wsp c (h.has u)
  obtain ⟨V,e⟩ := h.exists_glyph a.clear
  refine ⟨⟨V,e,fun _ f => W.glyph_injective (f.trans e.symm)⟩, ?_⟩
  intro P eq S
  rw [← h.echo_mark P r S, eq]
  constructor
  · intro b
    have d := a.echo h
    rw [h.own_show, ← e, h.own_glyph] at d
    have k := b.unique (h.neutral X) d
    rw [← e, ← W.show_mark U, k, W.show_mark]
  · intro k
    have d := a.echo h
    rwa [h.own_show, ← k, h.own_glyph] at d

end OAI.NumberTheory.Langlands.FundamentalCurve.WireClass
