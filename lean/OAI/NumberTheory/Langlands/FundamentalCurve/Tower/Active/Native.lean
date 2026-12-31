module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveFrame

import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Reading interval coefficients in an active realization

Marker lemma for AJ:integral.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active

open ArithmeticIntersections Arith
open scoped Ac

variable [ActiveWindowCore]
    {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] {J : Type} [Finite J] {y : J}
    (e : T.Active y) [e.Valid] (A : T.Atlas) [A.Valid]

attribute [local instance] tower_valid Realization.atlas_valid

/-- For use with a horizontal coefficient presented by an interval
on wire X. Specialize D to the upper endpoint, i to the inclusion,
H to the coefficient, q to projection. Then for x in this interval,
this gives the comparison for sections. -/
public theorem native_sections {X} (L : T.Level)
    (x : (T.prod J).pred X) (hx : (T.stage y L).mem x)
    (D H : e.R.Bundle) (hD : D.Neutral) (hH : H.Neutral)
    (i : Mor D.gen (e.F.bundle X).gen) (hi : D.Integral (e.F.bundle X) i)
    (q : Mor D.gen H.gen) (hq : D.Integral H q)
    (hk : q.ker ≤ i.pull (e.cut x))
    {w : ℝ} (hw : 0 ≤ w) :
    let M : e.tower.Level := L.map e.base e.m
    let t := ((e.atlas A).proj M).source
    let z := q.push (i.pull (e.cut x))
    M.sample.Core H z ∧
    (q ▷ₐ (t.T w).gen).pull (t.sections M.sample w H z) =
      (i ▷ₐ (t.T w).gen).pull
        ((e.mul X (A.wire hw)).hom.pull (e.cut (A.sections y hw x))) := by
  intro M t z
  have ha := M.sample_action
  have hc : M.sample.Core (e.F.bundle X) (e.cut x) :=
    (M.mem_iff_core _).mp ((e.stage L x).mpr hx)
  have hz : M.sample.Core H z := ha.core_push (ha.core_pull hc hD hi) hH hq
  refine ⟨hz, ?_⟩
  have s : t.SectionLaws M.sample :=
    ((e.atlas A).proj_isTape M).source_good.sectionLaws
  have eq : q.pull z = i.pull (e.cut x) :=
    (q.pull_push _).trans (sup_eq_left.mpr hk)
  rw [← s.sections_pull hw hz hD hq, eq, s.sections_pull hw hc hD hi,
    e.cut_sections]
  congr 1
  exact (e.atlas A).sections_proj hw hc

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active
