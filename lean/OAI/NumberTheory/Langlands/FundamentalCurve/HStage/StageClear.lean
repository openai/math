module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Clear
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointClearAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Recipe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.ArrowBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedEmb
import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AFBasic

/-! Applying the universal specialization in horizontal stages. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.HStage

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {W : WireClass R} (S : HStage R W)

theorem exact_wires : S.wires.toAF.Exact := by
  refine AF.Exact.of_seq ?_ S.realize.faithfulC
  exact (W.exact.seq R.exact_nObj).of_iso (S.realize.iso.symm.post R.obj)

theorem exact_wire_gen : (S.F.toAF.seq S.H.gen).Exact := by
  refine AF.Exact.of_seq ?_ S.realize.faithfulG
  exact (W.exact.seq R.exact_nGen).of_iso S.realize.gAI.symm

theorem wire_rank (X) : (S.F.bundle X).rank = len W.N X :=
  (S.realize.rank_eq _).symm.trans (R.rank_iso (S.realize.giso X))

theorem cut_inj {X} : Function.Injective (S.realize.cut (X := X)) :=
  S.realize.emb.injective

variable {S}

theorem Valid.clearTarget {c : Bool} (v : S.Valid c) : ClearTarget S.F where
  exact := S.exact_wires
  rank := S.wire_rank
  closed := by
    intro X p hp
    have hc : (W.ofN X).Clear (S.realize.cut p) := (S.realize.d_cut v.cutExact p).trans hp
    obtain ⟨Y, f, hf⟩ := WireClass.arrow_clear X hc
    refine ⟨f.range, ?_⟩
    change (S.F.toAF.seq S.H.gen).sub _ = _
    apply S.cut_inj
    rw [S.exact_wire_gen.sub_range, S.realize.cut_range, S.realize.arrow_map]
    exact hf

theorem Valid.clear [ClearAPI] (v : S.Valid false) {x : Point S.H}
    (h : ∀ X, x.ClearAt (S.F.bundle X)) : S.Clear x := by
  have d : (TFun.id W.N).toAF.SubquotDense :=
    fun X => ⟨X, X, _, _, (IsoA.refl X).hom_monic, (IsoA.refl X).hom_epic⟩
  obtain ⟨u⟩ := ClearAPI.universal S.F _ S.F.toAF (fun _ => .refl _) x v.clearTarget d
    v.generates h
  exact ⟨h, ⟨⟨u.F, u.rightExact, u.len_eq, u.id, u.factor⟩⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.HStage
