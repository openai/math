module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.TriangleAssignments
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Double
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.AreaBounds

/-!
# Folding a letter

Pillow doubles and assignments.

Any assignment is automatically congruent on maps equal on the triangle.
"Primitive given by piece totals" assignments become Letters: the metric
dependence goes away by testing on a pillow.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u

variable {ι : Type} {X : Type u} [MetricSpace X] [CuspComparison.{u}]

lemma charge_congr {f k : ι → ℂ → X} (e : ∀ i, EqOn (f i) (k i) patch) (g) :
    MeshGluing.charge g f = MeshGluing.charge g k :=
  tsum_congr fun i => energy_congr (e i) _

variable [WSpace X] [Space X]

lemma Letter.congr [ConformalMeshes] {b} (h : Letter b) {f k : ℂ → X}
    (hf : Thick f) (eq : EqOn f k patch) : b f = b k := by
  obtain ⟨L,hf⟩ := hf
  obtain ⟨_,_,_,_,_,hp,F,hF⟩ :=
    ConformalMeshes.house (Mesh.closed_pair false) smooth_flat (Mesh.fits_pair false f)
  let g (i : Bool) := cond i k f
  have e : ∀ i, EqOn f (g i) patch := by rintro (_|_); exact fun _ _ => rfl; exact eq
  have hg : FaceLip L g := fun i => patch_eq hf (e i)
  have id := h.closed hp F hg (fun i => (hF i).trans (e i))
  rw [← charge_congr (f := fun _ => f) e, ← h.closed hp F (fun _ => hf) hF] at id
  simp [tsum_fintype, g, Mesh.sign, Mesh.neg_pair] at id
  linarith

namespace Totals

variable {b : (ℂ → Op) → (ℂ → X) → ℝ} (h : Totals b)
include h

lemma on_mesh
    [Finite ι]
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S} (hp : M.Realizes g p)
    (F : S → X) {f : ι → ℂ → X} {L : ℝ≥0}
    (hf : FaceLip L f) (hF : ∀ i, EqOn (F ∘ p i) (f i) patch) :
    (∑' i, M.sign i * b (g i) (f i)) = (SurfaceEnergy.cost F).toReal - MeshGluing.charge g f := by
  have := hp.toPresents.compact
  have lip := fun i => patch_eq (hf i) (hF i).symm
  rw [← charge_congr (f := fun i => F ∘ p i) hF, MeshGluing.charge, ← h.closed hp F lip]
  refine tsum_congr fun i => ?_
  rw [h.congr (smooth_iff.mp hp.smooth i) (lip i) (hF i)]

variable [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X] [ConformalMeshes] [Letters.{u}]

lemma metric {g} (hg : Good g) {f} (hf : Thick f) :
    b g f = b (fun _ => 1) f := by
  obtain ⟨_,hf⟩ := hf
  let c : Cloth Bool := fun i => cond i (fun _ => 1) g
  have hc : Cloth.Smooth c := smooth_iff.mpr (by rintro (_|_); exact hg; exact good_one)
  obtain ⟨_,_,_,_,_,hp,F,hF⟩ :=
    ConformalMeshes.house (Mesh.closed_pair false) hc (Mesh.fits_pair false f)
  obtain ⟨_,h'⟩ := Letters.get X
  have id := (h.on_mesh hp F (f := fun _ => f) (fun _ => hf) hF).trans
    (h'.closed hp F (f := fun _ => f) (fun _ => hf) hF).symm
  simp [tsum_fintype, c, Mesh.sign, Mesh.neg_pair] at id
  linarith

lemma letter : Letter (b (fun _ => 1)) where
  bound := h.flat
  closed hp F _ _ hf hF := by
    rw [← h.on_mesh hp F hf hF]
    exact tsum_congr fun i => by rw [h.metric (smooth_iff.mp hp.smooth i) ⟨_,hf i⟩]

end Totals

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
