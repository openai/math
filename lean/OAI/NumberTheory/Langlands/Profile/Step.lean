module

public import OAI.NumberTheory.Langlands.Profile.Basic
public import OAI.NumberTheory.Langlands.StepFunctions

/-!
# Time-step profiles

Mainly for finite label groups.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Profile

open Set Multiplicative
open scoped NNReal

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

/-- A profile step in time, with left-open right-closed cells common to all labels. -/
def Step (f : Profile G) : Prop := Langlands.Step fun t g => f (ofAdd t, g)

namespace Step

variable {f g : Profile G}

lemma step (hf : f.Step) : Langlands.Step fun t g => f (ofAdd t, g) := hf

lemma section_step (hf : f.Step) (g : G) : Langlands.Step (fun t => f (ofAdd t, g)) :=
  hf.step.map (· g)

lemma of_section_step [Finite G] (hf : ∀ g, Langlands.Step (fun t => f (ofAdd t, g))) : f.Step :=
  StepOn.pi hf

lemma zero : (0 : Profile G).Step := Step.const (0 : G → ℝ)

lemma sup (hf : f.Step) (hg : g.Step) : (f ⊔ g).Step :=
  hf.step.map₂ hg.step (· ⊔ ·)

lemma inf (hf : f.Step) (hg : g.Step) : (f ⊓ g).Step :=
  hf.step.map₂ hg.step (· ⊓ ·)

lemma add (hf : f.Step) (hg : g.Step) : (f + g).Step :=
  hf.step.map₂ hg.step (· + ·)

lemma sub (hf : f.Step) (hg : g.Step) : (f - g).Step :=
  hf.step.map₂ hg.step (fun x y => (x - y) ⊔ 0)

lemma smul (hf : f.Step) (c : ℝ≥0) : (c • f).Step :=
  hf.step.map (c • ·)

lemma sum {ι : Type*} {f : ι → Profile G} {s : Finset ι} (hf : ∀ i ∈ s, (f i).Step) :
    (∑ i ∈ s, f i).Step :=
  Finset.sum_induction f Step (fun _ _ => add) zero hf

lemma restrict (hf : f.Step) {s : Set (TimeGroup G)} (hs : MeasurableSet s)
    (hst : Langlands.Step (fun t g => (ofAdd t, g) ∈ s)) : (f.restrict hs).Step := by
  classical
  exact hst.map₂ hf.step fun p v g => if p g then v g else 0

lemma strip {s : Set (TimeGroup G)} (hs : MeasurableSet s) (hc : IsCompact (closure s))
    (hst : Langlands.Step (fun t g => (ofAdd t, g) ∈ s)) (c : ℝ≥0) : (strip hs hc c).Step := by
  classical
  exact hst.map fun p g => if p g then (c : ℝ) else 0

variable [Group G] [IsTopologicalGroup G] [BorelSpace G]

lemma left (hf : f.Step) (z : TimeGroup G) : (f.left z).Step :=
  (hf.step.comp (g := fun t => -z.1.toAdd + t) (mapsTo_univ ..)
    (fun a => by simp only [neg_add_le_iff_le_add]; exact StepOn.mem_Iic _)).map
      (fun v g => v (z.2⁻¹ * g))

lemma right (hf : f.Step) (z : TimeGroup G) : (f.right z).Step :=
  (hf.step.comp (g := fun t => t + -z.1.toAdd) (mapsTo_univ ..)
    (fun a => by simp only [← sub_eq_add_neg, sub_le_iff_le_add]; exact StepOn.mem_Iic _)).map
      (fun v g => v (g * z.2⁻¹))

end Step
end OAI.NumberTheory.Langlands.Profile
