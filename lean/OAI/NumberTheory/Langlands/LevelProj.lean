module

public import OAI.NumberTheory.Langlands.AutLevel
public import OAI.NumberTheory.Langlands.HilbRep.HilbRepAverage
public import OAI.NumberTheory.Langlands.HilbRep.ASlope
public import OAI.NumberTheory.Langlands.AdeleMeasurableSpace

/-!
# Projection to a level
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Filter Topology
open MGL

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)

namespace MGL

open MeasureTheory.Langlands

variable (n F) (m : ℕ)

/-- Haar probability on the level subgroup, viewed as a measure on G. -/
def levelProb : Measure G := (haarProb (levelK n F m)).map Subtype.val

instance : IsProbabilityMeasure (levelProb n F m) :=
  (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance

lemma ae_levelProb : ∀ᵐ g ∂levelProb n F m, g ∈ levelK n F m :=
  (ae_map_iff measurable_subtype_coe.aemeasurable (isCompact_levelK n F m).measurableSet).mpr
    (Eventually.of_forall Subtype.property)

end MGL

namespace HilbRep

variable (π : HilbRep (MGL n (Adele F))) (m : ℕ)

/-- Projection on the Hilbert space. -/
def levelProj : π →L[ℂ] π := (π.res (levelK n F m)).avg

lemma levelProj_apply (x : π) :
    π.levelProj m x = ∫ g, π.ρ g x ∂levelProb n F m := by
  rw [levelProb, integral_map measurable_subtype_coe.aemeasurable
    (π.continuous_ρ x).aestronglyMeasurable]
  exact (π.res (levelK n F m)).avg_apply x

lemma levelProj_mem_fixed (x : π) : π.levelProj m x ∈ π.fixed (levelK n F m) :=
  π.avg_mem_fixed _ x

lemma levelProj_eq_self {x : π} (hx : x ∈ π.fixed (levelK n F m)) :
    π.levelProj m x = x :=
  π.avg_of_mem_fixed _ hx

lemma ρ_mem_fixed_adelK {g : G} (hg : g ∈ adelK n F)
    {x : π} (hx : x ∈ π.fixed (levelK n F m)) :
    π.ρ g x ∈ π.fixed (levelK n F m) := by
  intro k hk
  have hc := conj_mem_levelK ((adelK n F).inv_mem hg) hk
  rw [inv_inv] at hc
  rw [← π.ρ_mul, show k * g = g * (g⁻¹ * k * g) by group, π.ρ_mul, hx _ hc]

lemma levelProj_preserves (d : ℕ) {x : π} (hx : x ∈ π.fixed (levelK n F d)) :
    π.levelProj m x ∈ π.fixed (levelK n F d) :=
  (π.res (levelK n F m)).avg_mem (π.isClosed_fixed _) fun k =>
    π.ρ_mem_fixed_adelK d (levelK_le_adelK k.property) hx

lemma levelProj_intertwines : π.arch.Intertwines π.arch (π.levelProj m) := by
  intro g x
  let σ := π.res (levelK n F m)
  have hi : σ.Intertwines σ (π.arch.ρ g) :=
    fun k y => (π.finite_intertwines ⟨k.val, (mem_levelK_iff.mp k.property).1⟩ g y).symm
  exact (hi.avg x).symm

/-- Projection lifted to smooth vectors for the archimedean group. -/
def levelProjSmooth : π.arch.Smooth →L[ℂ] π.arch.Smooth :=
  smoothMap _ (π.levelProj_intertwines m)

@[simp] lemma val_levelProjSmooth (v) :
    (π.levelProjSmooth m v).val = π.levelProj m v.val :=
  val_smoothMap ..

lemma val_levelProjSmooth_fixed (v) :
    (π.levelProjSmooth m v).val ∈ π.fixed (levelK n F m) := by
  rw [val_levelProjSmooth]
  exact π.levelProj_mem_fixed _ _

variable {m} (hm : 0 < m)

/-- Level projection/retraction. -/
def toLevel (hm : 0 < m) : π.arch.Smooth →L[ℂ] π.aLevel m :=
  ((π.levelProjSmooth m).codRestrict π.aSub (fun v =>
    π.mem_aSub_of_level hm (π.val_levelProjSmooth_fixed m v))).codRestrict _
    (fun v => π.val_levelProjSmooth_fixed m v)

@[simp] lemma val_toLevel (v) :
    (π.toLevel hm v).val.val = π.levelProjSmooth m v := rfl

@[simp] lemma aVal_toLevel (v) :
    π.aVal (π.toLevel hm v).val = π.levelProj m v.val :=
  π.val_levelProjSmooth m v

lemma toLevel_id {v : π.ASmooth} (hv : v ∈ π.aLevel m) :
    (π.toLevel hm v.val).val = v := by
  apply π.aVal_injective
  rw [aVal_toLevel]
  exact π.levelProj_eq_self m hv

lemma aLevel_completeSpace (hm : 0 < m) : CompleteSpace (π.aLevel m) := by
  let f (v : π.aLevel m) := v.val.val
  have hf : IsUniformInducing f :=
    (isUniformEmbedding_subtype_val.comp isUniformEmbedding_subtype_val).isUniformInducing
  have hi : Function.LeftInverse (π.toLevel hm) f :=
    fun v => Subtype.ext (π.toLevel_id hm v.property)
  exact hf.completeSpace (hi.isClosed_range
    (π.toLevel hm).continuous continuous_subtype_val.subtype_val).isComplete

instance [NeZero m] : CompleteSpace (π.aLevel m) := π.aLevel_completeSpace (NeZero.pos m)

end HilbRep

end OAI.NumberTheory.Langlands
