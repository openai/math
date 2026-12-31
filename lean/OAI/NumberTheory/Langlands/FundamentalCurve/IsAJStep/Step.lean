module

public import OAI.NumberTheory.Langlands.Profile.Basic
public import OAI.MeasureTheory.Langlands.ThinBoundaries
public import Mathlib.Topology.Semicontinuity.Basic

/-! Regular steps (§35). Open-cell representatives. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open MeasureTheory.Langlands

open Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

inductive IsAJStep : Profile G → Prop
| zero : IsAJStep 0
| box {x ℓ a : ℝ} {s : Set G} {f : Profile G} (hs : IsOpen s) (hb : HasThinBoundary s)
    (ha : 0 ≤ a) (hpos : 0 < ℓ) (hle : ℓ ≤ 1)
    (h : f.toFun = {z | z.1.toAdd ∈ Ioo x (x+ℓ) ∧ z.2 ∈ s}.indicator (fun _ => a)) :
    IsAJStep f
| add {f g} : IsAJStep f → IsAJStep g → IsAJStep (f+g)

theorem IsAJStep.lsc {f : Profile G} (h : IsAJStep f) : LowerSemicontinuous f := by
  induction h with
  | zero => exact lowerSemicontinuous_const
  | @box x ℓ a s f hs hb ha hp hle h =>
    rw [h]
    have ho : IsOpen {z : TimeGroup G | z.1.toAdd ∈ Ioo x (x+ℓ) ∧ z.2 ∈ s} :=
      (isOpen_Ioo.preimage (show Continuous (fun z : TimeGroup G => z.1.toAdd) from
        continuous_fst)).inter (hs.preimage continuous_snd)
    exact ho.lowerSemicontinuous_indicator ha
  | add _ _ hf hg => exact hf.add hg

end OAI.NumberTheory.Langlands.FundamentalCurve
