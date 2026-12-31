module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Mirror
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
import OAI.NumberTheory.Langlands.HeckeLFunctions.Dock.Valid.DockAir
import OAI.NumberTheory.Langlands.HeckeLFunctions.Truncation.Pulse.Bounded.PulseLoss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagGraph
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint.PaintCost
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Inserting a bright pulse; venue validity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Dock.Ready

open ArithmeticIntersections Arith FundamentalCurve Tower Scope TimeGroup WireSys
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {n : ℕ}

variable {k : Type} [Field k] {D : Dock T k} {M : Mosaic T n} {C : Fan.Chart T n}
  {X Y : B.R.N}

variable (h : D.Ready) {i : Fin n} (m : Fan.Mirror T i)
  {f : M.S.A X Y} {g : D.U.Pose n → B.R.view.A X Y}

include h

theorem bounded (hg : D.U.Back g) (ht : (D.pano M C).Tracks f g) :
    (D.pulse M m f g).Bounded where
  neutral _ := B.R.neutral_ofN X
  away := by
    obtain ⟨c,_,hc⟩ := D.U.back_height hg
    refine ⟨-c, fun l => ?_⟩
    let v := g (D.U.pose i l)
    have hv := h.height (f := v) (h.strict hg _).rat
    unfold wireDeg at hv
    erw [view_graph] at hv
    exact (EReal.coe_neg c).le.trans
      ((EReal.neg_le_neg_iff.mpr (EReal.coe_le_coe_iff.mpr (hc i l))).trans_eq hv.symm)
  graph := by
    let r (l) := h.toValid.ugraph (h.strict hg (D.U.pose i l)).rat
    have he : (C.Q.subUL (fun _ => T.D.sub)).cls r = C.s i (M.graph f) := by
      apply C.sub.incl.app_inj.mp
      exact (ht i).symm
    refine m.d.graph_wire B.R.nIncl (f := (D.pulse M m f g).f)
      (g := (M.paint m.e).arr f) ?_
    erw [← (M.paint m.e).graph f]
    exact m.reads.cut (C.sec i) he

variable [GoodModelAPI] [B.Valid]

theorem loss_pair {X' Y' : B.R.N} {f' : M.S.A X' Y'} {g' : D.U.Pose n → B.R.view.A X' Y'}
    (hg : D.U.Back g) (ht : (D.pano M C).Tracks f g)
    (hg' : D.U.Back g') (ht' : (D.pano M C).Tracks f' g') :
    IsZeroA (M.loss m.e f ⊗ₒ M.loss m.e f') :=
  (h.bounded m hg ht).tensor_loss (h.bounded m hg' ht')
    (Filter.Eventually.of_forall fun _ => h.apart (h.strict hg _) (h.strict hg' _))

variable [T.Valid] [InsertionAPI] [ActiveAPI]

theorem finite (hg : D.U.Back g) (ht : (D.pano M C).Tracks f g) (i) :
    M.colors.cost i f ≠ ⊤ := by
  obtain ⟨m⟩ := Fan.Mirror.exists_mirror (T := T) i
  change (M.beam i).cost f ≠ ⊤
  rw [M.matches_beam m.e f, Paint.cost, Paint.hue_graph]
  have q := (h.bounded m hg ht).limit_rat
  rw [Ne, EReal.toENNReal_eq_top_iff, EReal.neg_eq_top_iff]
  exact Bundle.d_ne_bot.mpr q

theorem valid_venue (hf : (D.venue M C).D.Family M.colors) :
    (D.venue M C).Valid :=
  h.toValid.venue_valid hf fun ht hg => h.finite hg ht

end OAI.NumberTheory.Langlands.HeckeLFunctions.Dock.Ready
