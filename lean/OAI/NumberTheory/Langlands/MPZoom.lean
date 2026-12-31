module

public import OAI.NumberTheory.Langlands.MP
public import OAI.NumberTheory.Langlands.Profile.Zoom

/-! Zooming multi-profiles. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open TimeGroup

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G]
  {ι : Type*}

/-- Zoom in each epoch. -/
def _root_.OAI.NumberTheory.Langlands.Finsupp.zoom (f : MP G ι) (z : TimeGroup G) : MP G ι :=
  f.mapRange (fun p ↦ p.zoom z) (Profile.zoom_zero z)

namespace MP

open Langlands

variable (f g : MP G ι) (z w : TimeGroup G)

@[simp] theorem zoom_apply (i : ι) : f.zoom z i = (f i).zoom z := rfl

@[simp] theorem zoom_zero : (0 : MP G ι).zoom z = 0 := by ext1; simp

@[simp] theorem zoom_single (i : ι) (p : Profile G) :
    (Finsupp.single i p).zoom z = Finsupp.single i (p.zoom z) :=
  Finsupp.mapRange_single ..

@[simp] theorem zoom_one : f.zoom 1 = f := by ext1; simp

@[simp] theorem zoom_zoom : (f.zoom z).zoom w = f.zoom (w * z) := by ext1; simp

@[simp] theorem zoom_add : (f + g).zoom z = f.zoom z + g.zoom z := by ext1; simp

@[simp] theorem zoom_sup : (f ⊔ g).zoom z = f.zoom z ⊔ g.zoom z := by ext1; simp

@[simp] theorem zoom_inf : (f ⊓ g).zoom z = f.zoom z ⊓ g.zoom z := by ext1; simp

@[simp] theorem zoom_sub : (f - g).zoom z = f.zoom z - g.zoom z := by ext1; simp

@[simp] theorem zoom_smul (c : ℝ≥0) : (c • f).zoom z = c • f.zoom z := by ext1; simp

@[simp] theorem support_zoom : (f.zoom z).support = f.support := by
  ext i
  rw [Finsupp.mem_support_iff, zoom_apply, Finsupp.mem_support_iff]
  apply not_congr
  exact ⟨fun h ↦ by simpa using congrArg (·.zoom z⁻¹) h, fun h ↦ by simp [h]⟩

end MP

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
