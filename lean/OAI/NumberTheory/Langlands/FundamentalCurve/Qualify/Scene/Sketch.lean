module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile
public import OAI.NumberTheory.Langlands.Profile.Pull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.TimeGroup.Skew

/-!
# Packaging and descending lsc profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open ArithmeticIntersections Set Filter Topology TimeGroup


variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [CompactSpace G]


structure Sketch {L : ℝ} (I : Box L) (g : TimeGroup G → ℝ) : Prop where
  lsc : LowerSemicontinuous g
  nn (z) : 0 ≤ g z
  fit (z) : g z ≤ I.profile z

variable {L : ℝ} {I : Box L} {g : TimeGroup G → ℝ}

def Sketch.pack (h : Sketch I g) : Profile G where
  toFun := g
  nonneg := h.nn
  isSignal := by
    refine ⟨h.lsc.measurable, (I.profile (G := G)).hasCompactSupport.mono ?_, ?_⟩
    · intro z hz
      exact ((lt_of_le_of_ne (h.nn z) (Ne.symm hz)).trans_le (h.fit z)).ne'
    · obtain ⟨C, hC⟩ := (I.profile (G := G)).bdd
      exact ⟨C, fun z => by rw [Real.norm_of_nonneg (h.nn z)]
                            exact (h.fit z).trans ((Real.le_norm_self _).trans (hC z))⟩

variable {H : Type} [Group H] [TopologicalSpace H]
    [MeasurableSpace H]
    [BorelSpace H] [CompactSpace H]
variable [T2Space H]

variable {q : G →ₜ* H}

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [MeasurableSpace H] [BorelSpace H] [CompactSpace H] [T2Space H] in
lemma onto_map (hq : Function.Surjective q) : Function.Surjective (TimeGroup.map q) := by
  rintro ⟨x,k⟩
  obtain ⟨y, rfl⟩ := hq k
  exact ⟨(x,y),rfl⟩

omit [BorelSpace G] in
lemma Sketch.descend (h : Sketch I g) (hq : Function.Surjective q)
    (fiber : ∀ z z', TimeGroup.map q z = TimeGroup.map q z' → g z = g z') :
    ∃ f : Profile H, LowerSemicontinuous f.toFun ∧ f ≤ I.profile ∧
      ∀ z, f (TimeGroup.map q z) = g z := by
  have sur := onto_map hq
  choose r hr using onto_map hq
  let f := g ∘ r
  have eq (z) : f (TimeGroup.map q z) = g z := fiber _ _ (hr _)
  have hf : Sketch I f := by
    refine ⟨lowerSemicontinuous_iff_isOpen_preimage.mpr ?_, fun z => h.nn _, ?_⟩
    · intro t
      apply ((TimePreserving.map q).isQuotientMap sur).isOpen_preimage.mp
      rw [← preimage_comp, show f ∘ (TimeGroup.map q) = g from funext eq]
      exact lowerSemicontinuous_iff_isOpen_preimage.mp h.lsc t
    · intro w
      obtain ⟨z,rfl⟩ := sur w
      rw [eq]
      refine (h.fit z).trans_eq ?_
      rw [Box.profile_apply, Box.profile_apply]
      rfl
  exact ⟨hf.pack, hf.lsc, hf.fit, eq⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
