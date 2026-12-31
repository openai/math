module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.Glyph
public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.PageTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedEmb
public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.PageCover
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AFBasic

/-! # Pages in the horizontal stage and their ambient cuts -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WireClass

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [R.NeutralTensor] (W : WireClass R) (U : R.wires.Sub)

abbrev gen : AF W.N R.G where
  obj X := (W.ofN X).gen
  map {X Y} f := (W.ofN X).map (W.ofN Y) (W.obj.map f)
  map_aid X := by exact (W.toN.seq R.nGen).map_aid X
  map_seq f g := by exact (W.toN.seq R.nGen).map_seq f g
  map_add f g := by exact (W.toN.seq R.nGen).map_add f g

omit [R.NeutralTensor] in
theorem exact_gen : W.gen.Exact := W.exact.seq R.exact_nGen

omit [R.NeutralTensor] in
theorem faithful_gen : W.gen.Faithful := W.faithful.seq R.faithful_nGen

omit [R.NeutralTensor] in
theorem glyph_eq {X : W.N} (V : Sb X) : W.glyph V = W.gen.sub V := rfl

abbrev quill : Quill (W.deck U).H W.N := Quill.over (W.deck U).F

abbrev book := (W.quill U).D

variable {a b : W.book U}

local notation "Q" => W.quill U

abbrev script (a : W.book U) : (W.deck U).H.Bundle := Bundle.of ((Q).U a)
abbrev desk (a : W.book U) := W.board U ((Q).P a)
abbrev pageCut (a : W.book U) : (W.desk U a).Cut :=
  (W.desk U a).fiber ((Q).i a).range
abbrev sheet (a : W.book U) := W.ofN ((Q).P a)
abbrev printCut (a : W.book U) : (W.sheet U a).Cut :=
  W.showCut U (W.pageCut U a)

theorem rational_page (a : W.book U) : (W.desk U a).Rational (W.pageCut U a) :=
  (W.desk U a).rational_fiber _

theorem page_sat (a : W.book U) :
    (W.desk U a).IsSat (W.pageCut U a) ((Q).i a).range :=
  ⟨rfl,((Q).ok a).bundle⟩

theorem print_rk (a : W.book U) : rk (W.printCut U a) = (W.deck U).H.rk ((Q).U a) := by
  rw [printCut, W.display_rk]
  refine ((W.desk U a).rank_fiber _).trans ?_
  have hm : ((Q).i a).factor.Monic := Mor.Monic.of_seq (g := ((Q).i a).range.incl)
    (by rw [Mor.factor_incl]; exact ((Q).ok a).monic)
  exact (W.deck U).H.rk_iso (hm.isIso (Mor.factor_epic _)).iso.symm

theorem page_map (a : W.book U) :
    W.pageCut U a = ((W.script U a).map (W.desk U a) ((Q).i a)).range :=
  Bundle.fiber_range (W.script U a) (W.desk U a) ((Q).i a)

theorem page_d (a : W.book U) :
    (W.desk U a).d (W.pageCut U a) = (W.deck U).H.deg ((Q).U a) := by
  rw [page_map]
  exact (W.script U a).d_range _ ((Q).ok a)

theorem show_inf {X : W.N} (p q : (W.board U X).Cut) :
    W.showCut U (p ⊓ q) = W.showCut U p ⊓ W.showCut U q := by
  simp only [← frame_cut, TMap.Plate.cut_inf]

theorem print_nat (f : Mor a b) :
    W.send ((Q).P.map f) (W.printCut U a) ≤ W.printCut U b := by
  rw [printCut, printCut, ← W.show_send, ← inf_eq_left, ← show_inf]
  congr 1
  rw [inf_eq_left, boardSend, pageCut, pageCut,
    ← Bundle.fiber_push]
  refine (W.desk U b).monotone_fiber ?_
  change ((Q).F.map _).push ((Q).i a).range ≤ ((Q).i b).range
  rw [← Mor.range_seq, ← Quill.natural]
  exact Mor.range_seq_le _ _

theorem show_bot (X : W.N) : W.showCut U (X := X) ⊥ = ⊥ :=
  (W.deck U).realize.emb.app_bot (X := X)

theorem show_ker {X Y : W.N} (f : Mor X Y) :
    W.showCut U ((W.board U X).fiber (W.boardMap U f).ker) = (W.gen.map f).ker := by
  let e := ((W.deck U).realize.frame_arrow f).pull ⊥
  rw [Bundle.fiber_ker (W.board U X) (W.board U Y), ← Mor.pull_bot, ← frame_cut]
  refine e.trans ?_
  change (W.gen.map f).pull ((W.frame U Y).cut ⊥) = _
  rw [frame_cut, show_bot, Mor.pull_bot]

abbrev nick (f : Mor a b) : W.book U :=
  (Q).spell _ _ (((Q).U.map f).ker.incl ≫ₐ (Q).i a) <| by
    refine (Sb.satMono_incl _ ?_).seq ((Q).ok a)
    exact (W.deck U).H.isBundle_quot_ker _

theorem print_nick (f : Mor a b) :
    W.printCut U (W.nick U f) =
      W.printCut U a ⊓ (W.gen.map ((Q).P.map f)).ker := by
  rw [printCut, printCut, ← W.show_ker U, ← show_inf, pageCut, pageCut, ← Bundle.fiber_inf]
  suffices (((Q).U.map f).ker.incl ≫ₐ (Q).i a).range =
      ((Q).i a).range ⊓ ((Q).F.map ((Q).P.map f)).ker from
    congrArg (fun v => W.showCut U ((W.desk U a).fiber v)) this
  rw [Mor.range_seq, Sb.range_incl, inf_comm, ← Mor.push_pull, ← Mor.ker_seq,
    ← Quill.natural, ((Q).ok b).monic.ker_seq]

theorem mul_align (X Y : W.N) : ((Q).F.mul X Y).hom = (W.mergeBoard U X Y).hom :=
  Mor.aid_seq _

theorem page_left (X : W.N) (a : W.book U) :
    W.pageCut U ((Q).J X ⊗ₒ a) = W.boardLeft U X (W.pageCut U a) := by
  let A := W.board U X
  rw [boardLeft, page_map W U a, pageCut, Quill.i_tensor, Quill.i_full, mul_align]
  erw [Bundle.fiber_range (A.tensor (W.script U a)),
    Bundle.map_seq _ (A.tensor (W.desk U a)), Bundle.map_tensor,
    Bundle.map_aid, Mor.range_seq]
  rw [(TensorExact.tLeft_exact _).sub_range]
  rfl

theorem print_left (X : W.N) (a : W.book U) :
    W.printCut U ((Q).J X ⊗ₒ a) = W.left X (W.printCut U a) := by
  rw [printCut, page_left]
  exact W.show_left U X _

section

variable {X Y Z : W.N}

omit [R.NeutralTensor]
theorem gen_wr (f : Mor X Y) (Z) :
    W.gen.map (f ▷ₐ Z) = W.gen.map f ▷ₐ W.gen Z := by
  refine (Bundle.map_tensor (W.ofN X) (W.ofN Z) (W.ofN Y) (W.ofN Z)
    (W.obj.map f) (aid _)).trans ?_
  rw [Bundle.map_aid]

theorem gen_wl (X) (f : Mor Y Z) :
    W.gen.map (X ◁ₐ f) = W.gen X ◁ₐ W.gen.map f := by
  refine (Bundle.map_tensor (W.ofN X) (W.ofN Y) (W.ofN X) (W.ofN Z)
    (aid _) (W.obj.map f)).trans ?_
  rw [Bundle.map_aid]

theorem gen_assoc (X Y Z : W.N) :
    W.gen.map (tAssoc X Y Z).hom = (tAssoc (W.gen X) (W.gen Y) (W.gen Z)).hom :=
  Bundle.map_tAssoc_hom (W.ofN X) (W.ofN Y) (W.ofN Z)

theorem rk_gen_map {f : Mor X Y} (hf : f.Monic) :
    rk (W.gen.map f).range = len W.N X :=
  (len R.G).rk_monic (W.exact_gen.map_monic hf)

end
end OAI.NumberTheory.Langlands.FundamentalCurve.WireClass
