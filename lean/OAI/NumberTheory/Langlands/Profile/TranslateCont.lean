module

public import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.Analysis.Langlands.Translate
import OAI.NumberTheory.Langlands.TimeGroupRegular

/-! Continuity of profile translation. -/

@[expose] public section

open MeasureTheory Filter

namespace OAI.NumberTheory.Langlands.Profile

open Analysis.Langlands

open TimeGroup

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [TopologicalSpace X] {f : X → Profile G} {z : X → TimeGroup G}

theorem continuous_left (hf : Continuous f) (hz : Continuous z) :
    Continuous fun x ↦ (f x).left (z x) :=
  isInducing_toL1.continuous_iff.mpr (continuous_toL1_comp
    (fun x ↦ (f x).integrable) (continuous_toL1.comp hf)
    (T := fun x y ↦ (z x)⁻¹ * y) ((hz.inv.comp continuous_fst).mul continuous_snd)
    (fun _ ↦ measurePreserving_mul_left _ _))

theorem continuous_right (hf : Continuous f) (hz : Continuous z) :
    Continuous fun x ↦ (f x).right (z x) :=
  isInducing_toL1.continuous_iff.mpr (continuous_toL1_comp
    (fun x ↦ (f x).integrable) (continuous_toL1.comp hf)
    (T := fun x y ↦ y * (z x)⁻¹) (continuous_snd.mul (hz.inv.comp continuous_fst))
    (fun _ ↦ measurePreserving_mul_right _ _))


@[fun_prop] theorem continuous_left_joint :
    Continuous (fun p : Profile G × TimeGroup G ↦ p.1.left p.2) :=
  continuous_left continuous_fst continuous_snd

@[fun_prop] theorem continuous_right_joint :
    Continuous (fun p : Profile G × TimeGroup G ↦ p.1.right p.2) :=
  continuous_right continuous_fst continuous_snd

end OAI.NumberTheory.Langlands.Profile
