module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DL.ProductDL
public import OAI.CategoryTheory.Langlands.Fishing.RangeStatement
import OAI.CategoryTheory.Langlands.Fishing.Solve
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.WireSys.AttainedTest
import OAI.NumberTheory.Langlands.WireSys.CocycleEmb

/-!
# Noncompact splitting for products and unary
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections


open WireSys CategoryTheory.Langlands.Fishing

/-- Splitting on wires and on intervals. -/
structure RangeSplit {C : Ac.{0}} [Tensor C] (S : WireSys C) : Prop where
  wires (X : C) : Solved S X
  models (M : S.Model) (X) : Solved (ofCategory M.cat) X

namespace DL

variable {B : Base} [B.Valid] {T : Tower B} (h : T.DL) {J : Type} [Finite J]

include h

private theorem via {S : WireSys B.R.N} (i : S.Emb (T.prod J)) (hi : i.Surjective) :
    RangeSplit S := by
  have := h.laws
  have := i.independent
  have hS := i.attained (by
    rw [Emb.surjective_iff.mp hi]
    exact Sub.attainClosed_top)
  constructor
  · intro X
    apply solved
    intro G _ _ _ _ _ _ _ _ e he
    have := standard_sigma G
    have ht := ((h.galois J).split _ (he.emb i)).emb (i.inv hi)
    rwa [← Emb.comp_label, i.inv_comp, Emb.id_label] at ht
  · intro M X
    have := (((h.models J).completeness i M).mp hS).attained
    let M' : (T.prod J).Model :=
      { M with
        cut := M.cut.comp (i.inv hi)
        surjective := by
          intro Y p
          obtain ⟨y, rfl⟩ := M.surjective p
          exact ⟨i y, congrArg (fun x => M.cut x) (i.inv_app _ _)⟩ }
    apply solved
    intro G _ _ _ _ _ _ _ _ e he
    exact (h.galois J).split_intervals M' e he

theorem range_split (J : Type) [Finite J] : RangeSplit (T.prod J) :=
  via h (.id _) (fun _ p => ⟨p, rfl⟩)

/-- fc:rec:split, applying also to intervals. -/
theorem unary_split : RangeSplit T.unary := by
  have := h.laws
  exact via h (T.axis ()) (fun _ => ProductLaws.axis_singleton ())

end DL
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
