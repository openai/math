module

public import OAI.NumberTheory.Langlands.RawPP.Length.LengthAlg
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic

/-! Rescaled system. Hidden behind an existential to avoid diamonds on rank instances. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RankPP

variable {C : Ac} (S : RankPP C ℝ) (r : ℝ)

theorem strict_rescale (hr : 0 < r) : (r • S.len).Strict :=
  fun _ _ _ h => mul_lt_mul_of_pos_left (S.strict h) hr

theorem exists_rescale (hr : 0 < r) : ∃ T, Nonempty (RankQuot (r • S.len) T) := by
  refine ⟨⟨S.toPP, _, S.strict_rescale r hr⟩,
    ⟨⟨RawPP.Hom.id _, fun p => ⟨p,rfl⟩, fun _ => rfl⟩⟩⟩

def rescale (hr : 0 < r) : RankPP C ℝ :=
  (S.exists_rescale r hr).choose

def rescaleQuot (hr : 0 < r) : RankQuot (r • S.len) (S.rescale r hr) :=
  Classical.choice (S.exists_rescale r hr).choose_spec

end OAI.NumberTheory.Langlands.RankPP
