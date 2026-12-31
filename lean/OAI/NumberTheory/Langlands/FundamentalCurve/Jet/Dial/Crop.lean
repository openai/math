module

public import OAI.NumberTheory.Langlands.Profile.Basic

/-!
# Crop profiles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open Set Profile

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G]
  (f : Profile G) {E F : Set (TimeGroup G)} (e : MeasurableSet E) (d : MeasurableSet F)

lemma crop_le : f.restrict e ≤ f :=
  fun x => indicator_apply_le' (fun _ => le_rfl) (fun _ => f.nonneg_apply x)

lemma crop_all : f.restrict .univ = f := by ext; simp

lemma crop_empty : f.restrict .empty = 0 := by ext; simp

lemma crop_union : f.restrict (e.union d) = f.restrict e ⊔ f.restrict d := by
  ext x
  by_cases h : x ∈ E <;> by_cases k : x ∈ F <;> simp [indicator, h, k]

lemma crop_inter : f.restrict (e.inter d) = f.restrict e ⊓ f.restrict d := by
  ext x
  by_cases h : x ∈ E <;> by_cases k : x ∈ F <;> simp [indicator, h, k]

lemma crop_sub : f - f.restrict e.compl = f.restrict e := by
  ext x
  by_cases h : x ∈ E <;> simp [indicator, h]

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
