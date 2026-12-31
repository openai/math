module

public import OAI.NumberTheory.Langlands.RealizationBasic
public import OAI.NumberTheory.Langlands.LevelProj
public import OAI.NumberTheory.Langlands.HilbRep.SmoothPlot

/-!
# Smoothness on archimedean factors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open LieTheory.Langlands

open _root_.MeasureTheory Filter Topology
open MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)
local notation "A" => ArchGL n F

namespace HilbRep

variable {π : HilbRep (MGL n (Adele F))} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] {m : ℕ} (hm : 0 < m)
  (T : π.aLevel m →L[ℂ] E)

include hm

private lemma level_orbit (v : π.aLevel m) (a : A) :
    T (π.archLevel a v) = T.comp (π.toLevel hm) (π.arch.sρ a v.val.val) := by
  change _ = T _
  rw [← val_aρ_ofArch]
  exact congr_arg T (Subtype.ext (π.toLevel_id hm (π.aρ_ofArch_mem a v.property)).symm)

variable [CompleteSpace E]

lemma smooth_level_orbit (v : π.aLevel m) :
    LieTheory.Langlands.Smooth (fun a => T (π.archLevel a v)) := by
  simp_rw [level_orbit hm]
  exact π.arch.orbit_clm_smooth _ _

lemma leftItr_level_orbit (v : π.aLevel m) (xs : List (LieAlg A)) :
    leftItr xs (fun a => T (π.archLevel a v)) =
      fun a => T (π.archLevel a ⟨π.adρs xs v, π.adρs_mem xs v.property⟩) := by
  simp_rw [level_orbit hm]
  exact π.arch.leftItr_orbit_clm _ _ _

end HilbRep

namespace AutoRealization

variable {π : HilbRep (MGL n (Adele F))} (r : AutoRealization π)

lemma smooth_ofArch (v : π.ASmooth) (g : G) :
    Smooth (fun a : A => r.form v (g * ofArch a)) := by
  obtain ⟨m, hm, hv⟩ := π.exists_level v
  simp_rw [form_mul]
  exact HilbRep.smooth_level_orbit hm (r.formLevel hm g) ⟨v, hv⟩

lemma leftItr_ofArch (v : π.ASmooth) (g : G) (xs : List (LieAlg A)) :
    leftItr xs (fun a => r.form v (g * ofArch a)) =
      fun a => r.form (π.adρs xs v) (g * ofArch a) := by
  obtain ⟨m, hm, hv⟩ := π.exists_level v
  simp_rw [form_mul]
  exact HilbRep.leftItr_level_orbit hm (r.formLevel hm g) ⟨v, hv⟩ xs

end AutoRealization

end OAI.NumberTheory.Langlands
