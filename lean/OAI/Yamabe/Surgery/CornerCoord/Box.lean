module

public import OAI.Yamabe.Surgery.CornerFans
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.MetricSpace.Thickening

namespace OAI

/-! Uniform neighborhoods around a corner torus. -/

set_option autoImplicit false

public section

namespace Yamabe.Surgery.CornerCoord

open Set Filter Topology

theorem box_mono : Monotone box :=
  fun _ _ le _ hx => ⟨lt_of_lt_of_le hx.1 le, lt_of_lt_of_le hx.2 le⟩

theorem OnCore.mem_box {x : CornerCoord} (hx : OnCore x) {r : ℝ} (hr : 0 < r) : x ∈ box r := by
  simp [box, hx.1, hx.2, hr]

theorem isCompact_onCore : IsCompact {x | OnCore x} := by
  have h : IsCompact ({0} ×ˢ (univ : Set UnitAddCircle) : Set (ℝ × UnitAddCircle)) :=
    isCompact_singleton.prod isCompact_univ
  convert h.prod h using 1
  ext
  simp [OnCore]

theorem uniform_box {P : CornerCoord → Prop}
    (h : ∀ x, OnCore x → ∀ᶠ y in 𝓝 x, P y) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ box r, P y := by
  obtain ⟨r, hr, hsub⟩ := isCompact_onCore.exists_thickening_subset_open
    (s := {x | OnCore x}) (t := interior {y | P y}) isOpen_interior
    (fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx))
  refine ⟨r, hr, fun y hy => interior_subset (hsub (Metric.mem_thickening_iff.mpr ?_))⟩
  refine ⟨((0, y.1.2), (0, y.2.2)), ⟨rfl, rfl⟩, ?_⟩
  simpa [box, Prod.dist_eq, max_lt_iff, hr] using hy

theorem uniform_box_prod {A : Type*} {l : Filter A} {P : A → CornerCoord → Prop}
    (h : ∀ x, OnCore x → ∀ᶠ y in l ×ˢ 𝓝 x, P y.1 y.2) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in l, ∀ y ∈ box r, P a y := by
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_prod_iff.mp
    (isCompact_onCore.mem_prod_nhdsSet_of_forall (s := {y | P y.1 y.2}) h)
  obtain ⟨r, hr, hsub⟩ := uniform_box (P := fun y => y ∈ t)
    (mem_nhdsSet_iff_forall.mp ht)
  exact ⟨r, hr, eventually_of_mem hs fun a ha y hy => @hst (a, y) ⟨ha, hsub y hy⟩⟩

end Yamabe.Surgery.CornerCoord

end

end OAI
