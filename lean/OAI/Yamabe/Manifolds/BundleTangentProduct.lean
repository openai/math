module

public import OAI.Yamabe.Manifolds.BundleTangentFrame
public import OAI.Yamabe.Manifolds.Bundle.VectorSections

namespace OAI

/-!
# Tangent bundle of a product
-/

public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8

open Filter Topology Set
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n : ℕ∞} {s : Set X} {x : X}

variable [RegularModel X 1] [RegularModel Y 1]

theorem tangentBundle_frame_prod {p q : X × Y} (h : q ∈ chartSource p) :
    (tangentBundle (X × Y)).frame p q = ((tangentBundle X).frame p.1 q.1).prodCongr ((tangentBundle Y).frame p.2 q.2) := by
  rw [chartSource_prod] at h
  have h₁ : SmoothAt 1 (coord p.1) (Prod.fst q) := smoothAt_coord h.1
  have h₂ : SmoothAt 1 (coord p.2) (Prod.snd q) := smoothAt_coord h.2
  rw [tangentBundle_frame h.1, tangentBundle_frame h.2]
  apply tangentBundle_frame_of_eq (L := (coordDiff p.1 h.1).prodCongr (coordDiff p.2 h.2))
  rw [show coord p = fun z => ((coord p.1 ∘ Prod.fst) z, (coord p.2 ∘ Prod.snd) z) from rfl,
    diff_prodMk (h₁.comp smoothAt_fst) (h₂.comp smoothAt_snd),
    diff_comp h₁ smoothAt_fst, diff_comp h₂ smoothAt_snd, diff_prod1, diff_prod2]
  rfl

theorem tangentBundle_prod_agreesWithin {s : Set (X × Y)} {p} :
    (tangentBundle (X × Y)).AgreesWithin (((tangentBundle X).pull Prod.fst).sum ((tangentBundle Y).pull Prod.snd)) s p := by
  refine Eventually.of_forall fun q => ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (chartSource_mem q)] with z hz using tangentBundle_frame_prod hz

end Yamabe.Manifolds

end

end

end OAI
