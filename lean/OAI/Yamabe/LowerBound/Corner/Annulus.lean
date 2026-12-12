module

public import OAI.Yamabe.LowerBound.Corner.AngularTransition
public import OAI.Yamabe.LowerBound.CornerCollapse
import OAI.Yamabe.MetricCollapse.Pullback
import OAI.Yamabe.MetricCollapse.LocalDecomposition

/-!
Collapse of the pulled-back cometric on the punctured corner cover.
-/

namespace OAI

noncomputable section
namespace Yamabe.LowerBound.Corner

open Filter Topology
open MetricCollapse Surgery Manifolds
open scoped Yamabe.NormedInstances

/-- VerticalChange (angular) directions in the cover. -/
@[expose] public def coverVertical : Submodule ℝ Cover := Submodule.prod ⊥ ⊤

public theorem mem_coverVertical {v : Cover} : v ∈ coverVertical ↔ v.1 = 0 := by simp [coverVertical]

variable {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [Space X] [Model X E] [RegularModel X ⊤]
variable {e : ExceptionalChart X} {s : FamilyField X}

abbrev cornerVertical := angularSubspace.prod angularSubspace

open CornerCoord

/-- Strengthen CollapsesAtCorner from the core to a whole box. -/
theorem collapse_on_neighborhood (he : CollapsesAtCorner e s) :
    ∃ r : ℝ, 0 < r ∧ r ≤ e.width ∧
      ∀ x : CornerCoordinates, cornerProjection x ∈ box r → LocalDecomposition cornerVertical (s.pull (e ∘ cornerProjection)) x True := by
  let P (x : CornerCoord) :=
    ∃ y, cornerProjection y = x ∧ LocalDecomposition cornerVertical (s.pull (e ∘ cornerProjection)) y True
  have h : ∀ x, OnCore x → ∀ᶠ w in 𝓝 x, P w := by
    intro x hx
    obtain ⟨y, rfl⟩ := cornerProjection_surjective x
    apply (localDiffeomorphismAt_cornerProjection y).localHomeomorphismAt.eventually_iff.mpr
    exact (he y hx.1 hx.2).eventually.mono fun w hw => ⟨w, rfl, hw⟩
  obtain ⟨r, hr, hu⟩ := uniform_box h
  refine ⟨min r e.width, lt_min hr e.pos, min_le_right .., fun x hx => ?_⟩
  obtain ⟨y, hy, ht⟩ := hu _ (box_mono (min_le_left ..) hx)
  -- Transfer from y to x by translation.
  let f := (· + (y - x))
  have hv : VerticalChange cornerVertical cornerVertical f x := VerticalChange.add_right _
  have heq : f x = y := by simp [f]
  have hc : (e ∘ cornerProjection) ∘ f = e ∘ cornerProjection := by
    have hzero : cornerProjection (y - x) = 0 := by
      change cornerProjection y - cornerProjection x = 0
      rw [hy, sub_self]
    ext
    simp [f, cornerProjection_add, hzero]
  have hla : LocalDiffeomorphismAt ⊤ (e ∘ cornerProjection) (f x) :=
    (e.la (by rw [heq, hy]; exact box_mono (min_le_right ..) hx)).comp (localDiffeomorphismAt_cornerProjection _)
  rw [← heq] at ht
  exact (ht.pull hv).congr (by simpa only [hc] using s.pull_comp_eventually hla hv.localDiffeomorphismAt)

theorem dimensions : Module.finrank ℝ coverVertical = Module.finrank ℝ cornerVertical := by
  apply LinearEquiv.finrank_eq
  exact
    { toFun := fun v => ⟨((0, v.val.2.1), (0, v.val.2.2)), ⟨rfl, rfl⟩⟩
      invFun := fun w => ⟨(0, w.val.1.2, w.val.2.2), mem_coverVertical.mpr rfl⟩
      left_inv := fun v => Subtype.ext (Prod.ext (mem_coverVertical.mp v.property).symm rfl)
      right_inv := fun w => Subtype.ext <| Prod.ext
        (Prod.ext (mem_angularSubspace.mp w.property.1).symm rfl)
        (Prod.ext (mem_angularSubspace.mp w.property.2).symm rfl)
      map_add' := by intros; ext <;> simp
      map_smul' := by intros; ext <;> simp }

public theorem localDecomposition_overlap (he : CollapsesAtCorner e s) (j : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ e.width ∧
      ∀ x : Cover, ‖x.1‖ < r → x.1 ≠ 0 → LocalDecomposition coverVertical (s.pull (overlap e j)) x True := by
  obtain ⟨r, hr, hw, hu⟩ := collapse_on_neighborhood he
  refine ⟨r, hr, hw, fun x hx hn => ?_⟩
  obtain ⟨g, hg, eq, la, d, hd⟩ := transition e j hw hn hx
  have hv : VerticalChange coverVertical cornerVertical g x :=
    VerticalChange.of_increment la dimensions d <|
      Eventually.of_forall fun p hp => hd _ _ (mem_coverVertical.mp hp)
  have hla := (e.la (box_mono hw hg)).comp (localDiffeomorphismAt_cornerProjection _)
  exact ((hu _ hg).pull hv).congr <|
    (s.pull_eq_eventually eq).trans (s.pull_comp_eventually hla la)

end Yamabe.LowerBound.Corner

end

end OAI
