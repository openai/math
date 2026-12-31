module
import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.AFBasic

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Law
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI
public import OAI.NumberTheory.Langlands.Mor.QuotIso
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Mor.QuotIsoRank

/-!
# Generic features on a fitting profile
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open Combinatorics.Langlands

open ArithmeticIntersections Arith TimeGroup
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {A : R.Bundle}

variable {ι : Type}

section
variable (l : t.Label G) (s : Sample P G) (p : Jet.Port L) (w) (f : Profile G)

/-- Generic feature of an input. -/
abbrev feature : Input A G → (A.tensor (p.S t w)).Cut :=
  Input.globalCut (p.F l w) f (Jet.jet l s p w f A)

/-- Evaluating an expression on generic features. -/
abbrev eval (r : LatExpr ι) (x : ι → Input A G) :=
  r.eval fun j => feature l s p w f (x j)

/-- Generic colength. -/
def fee (r : LatExpr ι) (x : ι → Input A G) :=
  gap ⊤ (eval l s p w f r x)
end

namespace Feature

variable {l : t.Label G} {s : Sample P G} {p q : Jet.Port L} {w : ℝ}
variable (g : Jet.GenericLaws l s) {f h : Profile G}
include g

theorem anti (fit : p.Fits w f) (le : h ≤ f) {x : Input A G} (ok : x.OK s) :
    feature l s p w f x ≤ feature l s p w h x := by
  have a := g.packet.anti fit.valid
  have m := (tLeft A.gen).sub_mono (X := (p.S t w).gen)
  cases x with
  | fixed => exact sup_le_sup_left (m (a le)) _
  | jet Y => exact le_sup_left.trans ((g.lift fit).restrict ok le).le
  | step => exact m (a (inf_le_inf_right _ le))

theorem denom (fit : p.Fits w f) {x : Input A G} (ok : x.OK s) :
    p.D l w f A ≤ feature l s p w f x := by
  cases x with
  | fixed => exact le_sup_right
  | jet => exact (g.lift fit).den_le ok
  | step => exact (tLeft A.gen).sub_mono (g.packet.anti fit.valid inf_le_left)

theorem denom_eval (fit : p.Fits w f) (r : LatExpr ι) {x : ι → Input A G}
    (ok : ∀ j, (x j).OK s) :
    p.D l w f A ≤ eval l s p w f r x := by
  induction r with
  | leaf j => exact denom g fit (ok j)
  | sup _ _ ih => exact ih.trans le_sup_left
  | inf _ _ i j => exact le_inf i j

theorem eval_anti (fit : p.Fits w f) (le : h ≤ f) (r : LatExpr ι)
    {x : ι → Input A G} (ok : ∀ j, (x j).OK s) :
    eval l s p w f r x ≤ eval l s p w h r x :=
  r.eval_mono fun j => anti g fit le (ok j)

theorem res_quot (A : R.Bundle) (fit : p.Fits w f) (le : q ≤ p) (fit' : q.Fits w f) :
    (A.gen ◁ₐ p.resG q t w).QuotIso (p.D l w f A) (q.D l w f A) :=
  (g.packet.res fit le fit').map (tLeft_rightExact _)

theorem res_le (fit : p.Fits w f) (le : q ≤ p) (fit' : q.Fits w f)
    {x : Input A G} (ok : x.OK s) :
    (A.gen ◁ₐ p.resG q t w).push (feature l s p w f x) ≤ feature l s q w f x := by
  cases x with

  | jet => exact Mor.push_le_iff.mpr ((g.lift fit).res ok le fit').ge
  | step k =>
    exact (res_quot g A (fit.mono (inf_le_left (b := k))) le
      (fit'.mono inf_le_left)).push_le
  | fixed X =>
    unfold feature
    rw [Input.globalCut, Input.globalCut, Mor.push_sup]
    apply sup_le_sup _ (res_quot g A fit le fit').push_le
    rw [← Sb.tensor_top, Sb.push_tensor, Mor.aid_push, ← Sb.tensor_top]
    exact Sb.tensor_mono le_rfl le_top

/-- Colength contracts on passed expression. -/
theorem fee_res (fit : p.Fits w f) (le : q ≤ p) (fit' : q.Fits w f)
    (r : LatExpr ι) {x : ι → Input A G} (ok : ∀ j, (x j).OK s) :
    fee l s q w f r x ≤ fee l s p w f r x := by
  let m := A.gen ◁ₐ p.resG q t w
  have a : eval l s p w f r x ≤ m.pull (eval l s q w f r x) := by
    induction r with
    | leaf j => exact Mor.push_le_iff.mp (res_le g fit le fit' (ok j))
    | sup _ _ i j =>
      exact sup_le (i.trans (m.pull_mono le_sup_left))
        (j.trans (m.pull_mono le_sup_right))
    | inf _ _ i j => exact (inf_le_inf i j).trans (m.pull_inf ..).ge
  unfold fee
  rw [← (res_quot g A fit le fit').gap_pull m.gap_gc le_top (denom_eval g fit' r ok), Mor.pull_top]
  exact gap_anti_right a _

end Feature

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
