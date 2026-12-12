module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PanelEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.AssignmentOnMesh

/-!
# Showering with assignments
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u

variable {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]

omit [Space X] [CompleteSpace X] [Nonempty X] in
lemma Thick.panel {f : ℂ → X} (hf : Thick f) {n} (p : Panel n) :
    Thick (f ∘ p.map) :=
  hf.comp ⟨_,p.lipschitz.lipschitzOnWith⟩ p.mapsTo

variable [WSpace X] [CuspComparison.{u}]

lemma Totals.stays [ConformalMeshes] [Letters.{u}] [DiskSpace X] [PureSpace X]
    {b : (ℂ → Op) → (ℂ → X) → ℝ} (h : Totals b) :
    Stays (b (fun _ => 1)) := by
  intro n f hf
  have shape (p : Panel n) : ∃ a c : ℂ, c ≠ 0 ∧ ∀ z, p.map z = a + c * z :=
    ⟨_,_, Complex.ofReal_ne_zero.mpr p.scale_ne, fun z => p.map_eq z⟩
  have hd : Pairwise fun i j : Panel n =>
      Disjoint (i.map '' interior patch) (j.map '' interior patch) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
    exact ne (Panel.eq_of_mem_interior hz (interior_subset hw) e.symm).1
  obtain ⟨g,hg,eq⟩ := h.cut Panel.map shape (Panel.iUnion_piece n) hd hf.choose_spec
  rw [shower, eq, tsum_fintype]
  exact Finset.sum_congr rfl fun p _ =>
    (h.metric (smooth_iff.mp hg p) (hf.panel p)).symm

variable [Pan.{u}]

lemma Letter.shower {b : (ℂ → X) → ℝ} (h : Letter b) (n) :
    Letter (shower b n) where
  bound {f _} hf := by
    have th : Thick f := ⟨_,hf⟩
    rw [MeshCosts.shower, mapArea, Panel.integral_eq_sum (CuspComparison.area th) n]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun p _ => ?_)
    exact (h.bound (th.panel p).choose_spec).trans_eq (Pan.area th p).symm
  closed {ι _ _ _ _ _ M g u} hp F {f L} hf hF := by
    let := Fintype.ofFinite ι
    have hr : FaceLip (L * (MetricMesh.step n).toNNReal) (loom f n) :=
      fun p => (hf p.1).comp p.2.lipschitz.lipschitzOnWith p.2.mapsTo
    have eq := h.closed (hp.refine n) F hr (fun p _ hz => hF _ (p.2.mapsTo hz))
    have he : MeshGluing.charge (loom g n) (loom f n) = MeshGluing.charge g f := by
      simp only [MeshGluing.charge, tsum_fintype]
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => Pan.energy (smooth_iff.mp hp.smooth i) ⟨_,hf i⟩ n
    rw [he, tsum_fintype, Fintype.sum_prod_type] at eq
    rw [← eq]
    simp only [tsum_fintype, Mesh.sign, Mesh.refine_neg, MeshCosts.shower, Finset.mul_sum, loom]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
