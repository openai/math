module

public import OAI.MeasureTheory.Langlands.MapOrZero
public import OAI.NumberTheory.Langlands.Blocks.Unipotent
public import OAI.MeasureTheory.Langlands.MatrixGroupMeasurable
public import OAI.NumberTheory.Langlands.HaarBase
public import Mathlib.MeasureTheory.Constructions.Pi
import OAI.NumberTheory.Langlands.ModularCharacter
import OAI.MeasureTheory.Langlands.Triangular

/-!
# Haar measure on unipotent radicals

The product of additive Haar in the strictly upper-block entries is a left and right
Haar measure. In particular these groups are unimodular.
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology

namespace OAI.NumberTheory.Langlands

variable {n : ℕ} {R : Type} [CommRing R]

namespace Blocks

open MeasureTheory.Langlands

variable {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)

variable [MeasurableSpace R] in
/-- Product Haar measure in unipotent coordinates. -/
def unipotentHaar (dx : Measure R) : Measure (s.unipotent R) :=
  mapOrZero s.unipotentEquiv.symm (Measure.pi (fun _ ↦ dx))

variable [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  [LocallyCompactSpace R] [SecondCountableTopology R]

section

variable [MeasurableSpace R] [BorelSpace R] (dx : Measure R)

lemma measurePreserving_unipotentEquiv_symm :
    MeasurePreserving s.unipotentEquiv.symm (Measure.pi (fun _ ↦ dx)) (s.unipotentHaar dx) :=
  ⟨s.continuous_unipotentEquiv_symm.measurable,
    (mapOrZero_eq_map s.continuous_unipotentEquiv_symm.measurable.aemeasurable).symm⟩

lemma measurePreserving_unipotentEquiv :
    MeasurePreserving s.unipotentEquiv (s.unipotentHaar dx) (Measure.pi (fun _ ↦ dx)) :=
  MeasurePreserving.symm s.unipotentHomeomorph.symm.toMeasurableEquiv
    (s.measurePreserving_unipotentEquiv_symm dx)

variable [dx.IsAddHaarMeasure]

private lemma map_triangle (f : s.unipotent R → s.unipotent R) (hf : Continuous f)
    (h : ∀ p x y, (∀ q, s.gap q < s.gap p → s.unipotentEquiv x q = s.unipotentEquiv y q) →
      s.unipotentEquiv (f x) p - s.unipotentEquiv x p =
      s.unipotentEquiv (f y) p - s.unipotentEquiv y p) :
    (s.unipotentHaar dx).map f = s.unipotentHaar dx := by
  let T (x : s.Upper → R) := s.unipotentEquiv (f (s.unipotentEquiv.symm x)) - x
  have hc : Continuous T :=
    (s.continuous_unipotentEquiv.comp
      (hf.comp s.continuous_unipotentEquiv_symm)).sub continuous_id'
  have hm := measurePreserving_triangular (fun _ ↦ dx) s.gap hc.measurable (fun p x y hxy ↦ by
    simpa [T] using h p (s.unipotentEquiv.symm x) (s.unipotentEquiv.symm y) (by simpa using hxy))
  have e : f = s.unipotentEquiv.symm ∘ (fun x ↦ T x + x) ∘ s.unipotentEquiv := by
    funext x; simp [T]
  rw [e]
  exact ((s.measurePreserving_unipotentEquiv_symm dx).comp
    (hm.comp (s.measurePreserving_unipotentEquiv dx))).map_eq

instance : IsHaarMeasure (s.unipotentHaar dx) where
  toIsFiniteMeasureOnCompacts := by
    rw [← (s.measurePreserving_unipotentEquiv_symm dx).map_eq]
    exact IsFiniteMeasureOnCompacts.map _ s.unipotentHomeomorph.symm
  toIsOpenPosMeasure := by
    rw [← (s.measurePreserving_unipotentEquiv_symm dx).map_eq]
    exact s.continuous_unipotentEquiv_symm.isOpenPosMeasure_map s.unipotentEquiv.symm.surjective
  map_mul_left_eq_self g := by
    apply s.map_triangle dx (g * ·) (continuous_const.mul continuous_id')
    intro p x y hxy
    rw [unipotentEquiv_mul, unipotentEquiv_mul,
      s.mulTail_congr p (fun _ _ ↦ rfl) hxy]
    abel

instance : IsMulRightInvariant (s.unipotentHaar dx) where
  map_mul_right_eq_self g := by
    apply s.map_triangle dx (· * g) (continuous_id'.mul continuous_const)
    intro p x y hxy
    rw [unipotentEquiv_mul, unipotentEquiv_mul,
      s.mulTail_congr p hxy (fun _ _ ↦ rfl)]
    abel

end

instance : Unimodular (s.unipotent R) := by
  borelize R
  exact unimodular_of_right (s.unipotentHaar addHaar)

end Blocks

/-- Product Haar measure for the standard upper unipotent. -/
abbrev MGL.unipHaar (n : ℕ) [MeasurableSpace R] (dx : Measure R) : Measure (MGL.unip n R) :=
  (Blocks.ones n).unipotentHaar dx

end OAI.NumberTheory.Langlands
