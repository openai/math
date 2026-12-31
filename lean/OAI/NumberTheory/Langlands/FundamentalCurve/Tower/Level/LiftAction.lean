module

public import OAI.NumberTheory.Langlands.LWireBasic
public import OAI.NumberTheory.Langlands.WireSys.Sub.IsInclusion.Inclusion
import OAI.NumberTheory.Langlands.ArrowBasic
import OAI.NumberTheory.Langlands.SbFactor

/-! # Tests for the lifted wire action -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open scoped Ac
open ArithmeticIntersections Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L M : T.Level)
variable {X Y : B.R.NG}

theorem liftCut_ker (f : Mor (L.wire X).gen (L.wire Y).gen) :
    L.liftCut f.ker = (B.R.ng.map (L.liftArrow f)).ker :=
  (L.horiz false).realize.cut_ker f

theorem liftCut_range (f : Mor (L.wire X).gen (L.wire Y).gen) :
    L.liftCut f.range = (B.R.ng.map (L.liftArrow f)).range :=
  (L.horiz false).realize.cut_range f

/-- Adequacy of the chosen horizontal translations. -/
@[expose] def LiftAction : Prop :=
  ∀ z : L.Z, (L.horiz false).Lifts (L.horiz false).toArithModel
    (L.D.action.act z) (L.D.translate false z)

variable [ResolutionAPI false]

private theorem validH : (L.horiz false).Valid false :=
  L.D.sub.horiz_valid false (by simp)

theorem liftCut_cut (p : L.D.sub.sys.pred (show B.R.N from X)) :
    L.liftCut ((L.horiz false).cut p) = L.D.sub.incl p :=
  (validH L).realize_cut p

theorem LiftAction.liftCut (hl : L.LiftAction) (z : L.Z) (p : (L.wire X).Cut) :
    L.liftCut ((L.D.translate false z).cut p) = L.D.eval z (L.liftCut p) := by
  obtain ⟨q,rfl⟩ := (validH L).full p
  rw [hl z q,L.liftCut_cut,L.liftCut_cut]
  exact (L.D.eval_incl z q).symm

variable {m : BasedMap (L.horiz false).F (M.horiz false).F}
variable (h : L.D.sub.IsInclusion M.D.sub m)
include h

theorem liftCut_inclusion (p : (L.wire X).Cut) :
    M.liftCut (m.cut p) = L.liftCut p := by
  obtain ⟨q,rfl⟩ := (validH L).full p
  erw [h.cut,L.liftCut_cut,M.liftCut_cut]
  rfl

theorem liftArrow_inclusion (f : Mor (L.wire X).gen (L.wire Y).gen) :
    M.liftArrow (m.arrow f) = L.liftArrow f := by
  change B.R.ng.map (M.liftArrow (m.arrow f)) = B.R.ng.map (L.liftArrow f)
  apply Mor.graph_injective
  erw [← L.liftCut_genGraph,← M.liftCut_genGraph,← m.cut_genGraph]
  exact L.liftCut_inclusion M h _
