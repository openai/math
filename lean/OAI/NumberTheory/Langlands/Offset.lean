module

public import OAI.NumberTheory.Langlands.AutVolume
public import OAI.NumberTheory.Langlands.MGL.Arch

/-!
# Archimedean offsets

Use the determinant-normalized representative of a matrix at infinity
modulo the split real center. The normalization of Haar corresponds to
the chosen away level, taking donor maximal compact to have mass one.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory MGL Set

variable (n : ℕ) (F : Type) [Field F] [NumberField F]

/-- Probability normalization for marking. -/
def MGL.markMeasure : Measure (AutoSpace n F) :=
  (spaceMeasure n F univ)⁻¹ • spaceMeasure n F

def offsetSubgroup : Subgroup (ArchGL n F) :=
  (logDet.comp ofArch).ker

abbrev Offset : Type := offsetSubgroup n F

namespace Offset

variable {n F}

/-- Image in adelic GL. -/
def adel : Offset n F →* MGL n (Adele F) :=
  ofArch.comp (offsetSubgroup n F).subtype

@[fun_prop] lemma continuous_adel : Continuous (adel (n := n) (F := F)) :=
  continuous_ofArch.comp continuous_subtype_val

variable (n F)

instance : SecondCountableTopology (Offset n F) :=
  (show Topology.IsInducing (fun u : Offset n F ↦ u.val) from ⟨rfl⟩).secondCountableTopology

lemma isClosed_offsetSubgroup : IsClosed (offsetSubgroup n F : Set (ArchGL n F)) := by
  change IsClosed {x : ArchGL n F | logDet (ofArch x) = 1}
  exact isClosed_eq (continuous_logDet.comp continuous_ofArch) continuous_const

instance : LocallyCompactSpace (Offset n F) :=
  (isClosed_offsetSubgroup n F).locallyCompactSpace

variable {n F}

def tube (d : AutoSpace n F) :
    Offset n F × MGL n (Adele F) → AutoSpace n F :=
  fun x ↦ (adel x.1 * x.2)⁻¹ • d

/-- Normalization check on injective tubes. -/
def Calibrated (b : Subgroup (MGL n (Adele F))) (ν : Measure (Offset n F)) : Prop :=
  ∀ d U, MeasurableSet U → InjOn (tube d) (U ×ˢ b) →
    markMeasure n F (tube d '' (U ×ˢ b)) = ν U

variable (n F)

open Classical in
/-- Haar calibrated at level `b`. -/
def Haar (b : Subgroup (MGL n (Adele F))) : Measure (Offset n F) :=
  if h : ∃ ν : Measure (Offset n F), Measure.IsHaarMeasure ν ∧ Calibrated b ν then h.choose
  else Measure.haar

instance (b : Subgroup (MGL n (Adele F))) : Measure.IsHaarMeasure (Haar n F b) := by
  unfold Haar
  split
  · rename_i h; exact h.choose_spec.left
  · infer_instance

theorem calibrated_haar_of_exists (b : Subgroup (MGL n (Adele F)))
    (h : ∃ ν : Measure (Offset n F), Measure.IsHaarMeasure ν ∧ Calibrated b ν) :
    Calibrated b (Haar n F b) := by rw [Haar, dite_eq_left h]; exact h.choose_spec.right

end Offset
end OAI.NumberTheory.Langlands
