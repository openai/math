module

public import OAI.NumberTheory.Langlands.DOneLaw

/-!
# P1 `calculus:realize`: reading both completions

For any representative chart of a form. `CForm` uses extended d₁;
thus we display the d₁ completion as the whole finite-distance
component, and the d₂ completion as exactly the part with finite
second moment.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LForm

open Geometry.Langlands

open Filter Topology Finish MeasureTheory
open scoped Ac ENNReal

universe u
variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {P : FG C}
variable {L M : LForm P} {A B : FB C}

theorem Delta (a : L.Chart A) (b : M.Chart B) (h : L ≤ M) :
    Tendsto (fun t => ENNReal.ofReal ((len C).sb ((win t).map (leMap a b h)).ker))
      atTop (𝓝 (edist M L)) := by
  rw [edist_of_le h]
  refine (tendsto_wgap ..).congr (fun t => ?_)
  rw [wgap_defect h, defect, Integral.loss_eq _ a b]

theorem directed (L M : LForm P) :
    egap L M = edist L (L ⊓ M) := by
  rw [edist_of_le inf_le_left, egap_inf]

def finitePart (L : LForm P) : Set (CForm P) := {x | edist x (Finish.mk L) ≠ ∞}

theorem complete_finitePart (L : LForm P) : IsComplete (finitePart L) := by
  apply IsClosed.isComplete
  apply isOpen_compl_iff.mp
  refine EMetric.isOpen_iff.mpr ?_
  intro x hx
  refine ⟨∞,by simp,?_⟩
  intro y hy fy
  refine hx ((edist_triangle x y _).trans_lt ?_).ne
  rw [edist_comm x]
  exact ENNReal.add_lt_top.mpr ⟨hy,lt_top_iff_ne_top.mpr fy⟩

theorem Chart.completions (a : L.Chart A) :
    closure (Set.range (fun T => Finish.mk (a.put T))) = finitePart L ∧
    (∀ T U, edist (Finish.mk (a.put T)) (Finish.mk (a.put U)) =
      ENNReal.ofReal (rdist T U)) ∧
    CompleteSpace L.Cell ∧ DenseRange a.embed ∧
    (∀ T U, dist (a.embed T) (a.embed U) = d₂ T U) := by
  refine ⟨Set.Subset.antisymm (closure_minimal ?_ (complete_finitePart L).isClosed)
    (fun _ => a.dense_put _), a.edist_put, inferInstance, a.dense_embed, a.dist_embed⟩
  rintro _ ⟨T,rfl⟩
  exact (a.embed T).same.edist.ne

theorem finite_second (x : CForm P) {μ}
    (f : x ∈ finitePart L) (h : EBT.TransLaw x (Finish.mk L) μ) :
    EBT.Same x (Finish.mk L) ↔ (∫⁻ t, ENNReal.ofReal (t^2) ∂μ) < ∞ := by
  rw [← EBT.action_finite, h.action_eq f]

end OAI.NumberTheory.Langlands.LForm
