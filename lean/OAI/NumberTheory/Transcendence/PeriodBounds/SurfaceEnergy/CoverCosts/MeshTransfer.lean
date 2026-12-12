module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.CommonCover
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveTotals

/-!
# Transferring mesh costs

With the certificate of `Turret.choose` relating a finite-monodromy
surface and a trivializing surface, this lemma identifies a mesh
total with a closed cost on the trivializing surface.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

open MeshCosts

universe u

namespace Tall

variable {ι U S : Type} [TopologicalSpace U] {q : U → S}
  {M : Mesh ι} {g : Cloth ι} {ℓ : ι → ℂ → U} {N : Subgroup (deck q)}
  {d : ℕ}
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [CompactSpace T]
  {r : U → T} {M' : Mesh (ι × Fin d)} {t : ι × Fin d → ℂ → T}
  [Finite ι]

/-- Cost version of the transfer. Uses `Sealed` at the **diagonal** pair of universes. -/
theorem charge [Tablet.{u}] [Sealed.{u, u}]
    (h : Tall M g ℓ N d r M' t)
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
    {ρ : deck q →* (X ≃ᵢ X)} {f : U → X} {F : T → X} {L : ℝ≥0}
    (hf : Equivariant ρ f) (hF : ∀ x, F (r x) = f x)
    (hl : FaceLip L (fun i => f ∘ ℓ i))
    {B : Form X} (hb : B.Valid) (hi : ∀ γ, B.MapsTo B (ρ γ)) :
    cost F ≠ ⊤ ∧ (cost F).toReal = d * B.meshJ M g (fun i => f ∘ ℓ i) := by
  have hL := h.lip hf hF hl
  have hw := Tablet.wax X
  rw [← hw.mesh hb h.realizes F hL]
  refine ⟨ENNReal.ofReal_ne_top, ?_⟩
  rw [ENNReal.toReal_ofReal ((hw.faces hb.toLocal).range M' h.realizes.smooth hL).1]
  have hface (a) : B.faceJ (M'.neg a) ((g ∘ Prod.fst) a) (F ∘ t a) =
      B.faceJ (M.neg a.1) (g a.1) (f ∘ ℓ a.1) := by
    obtain ⟨γ, hγ⟩ := h.branch hf hF a
    have hg : Good (g a.1) :=
      ⟨h.realizes.smooth.contDiff a, h.realizes.smooth.pos a⟩
    rw [h.sign]
    exact (Sealed.congr hb.toLocal hb.toLocal (ρ γ).isometry (hi γ) _ hg (hl a.1) hγ).2
  unfold Form.meshJ
  let := Fintype.ofFinite ι
  simp_rw [hface]
  simp [tsum_fintype, Fintype.sum_prod_type, Finset.mul_sum]

end Tall

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
