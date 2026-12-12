module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FiniteCostEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.InvariantMean
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ScaledPrimitives
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveTotals
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EnergyEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FormPreservation
import OAI.NumberTheory.Transcendence.Schanuel.Places.ProductFormula

/-!
# Averaging for commuting symmetries

Averaging on triangles uses Mint. Then the special property on Coast
follows using just finitely many triangles up to arbitrarily small error,
even if the domain is noncompact.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Places

universe u v

-- Extracted to expose the triangle formula with a specified mean.
theorem diamond_total [BoundaryRecovery.{u}] [Comb.{u}] [Mint.{u}] [SurfaceValidity.{u}]
    [DilationBounds.{u,u}] [Sealed.{u,u}] [Scale.{u,u}] [FiniteCostEstimates.{u,u}]
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {B : Form X} (hB : B.Valid)
    {G : Type v} [CommMonoid G] (a : G →* (X ≃ᵢ X)) (hw : ∀ s, WMap (a s))
    {m : (G → ℝ) →ₗ[ℝ] ℝ} (const : ∀ c : ℝ, m (fun _ => c) = c) (level : Level m)
    (shift : ∀ ⦃f⦄ ⦃c⦄, (∀ s, |f s| ≤ c) → ∀ t, m (fun s => f (s*t)) = m f) :
    ∃ D, Diamond a B D ∧
      ∀ {f}, Thick f → D.total f patch = m (fun s => B.total (a s ∘ f) patch) := by
    let C s := drawn B (a s) 1
    have h s : (C s).Valid := (DilationBounds.melt (hw s) one_pos
      (fun _ _ => by rw [(a s).isometry.dist_eq, one_mul]) hB).valid
    obtain ⟨D,hD,b⟩ := gem h const level
    have cof s f : old (C s) f = B.total (a s ∘ f) patch := by
      simp [old,C,Form.total,drawn]
    have total {f} (hf : Thick f) : D.total f patch = m (fun s => B.total (a s ∘ f) patch) := by
      change old D f = _
      simpa only [cof] using b hf
    have face {f} (hf : Thick f) u g :
        D.faceJ u g f = m (fun s => B.faceJ u g (a s ∘ f)) := by
      cases u <;>
        simp [Form.faceJ, total hf, energy_post (a _).isometry, mean_add, mean_neg, const]
    have keep e (he : Isometry e) (hc : ∀ s x, a s (e x) = e (a s x))
        (hB' : B.MapsTo B e) : D.MapsTo D e := by
      refine (Sealed.criterion hD.toLocal hD.toLocal he).mpr fun f _ hf => ?_
      have hf : Thick f := ⟨_,hf⟩
      rw [total (hf.post he.lipschitzWith), total hf]
      refine congrArg m (funext fun s => ?_)
      rw [show a s ∘ e ∘ f = e ∘ a s ∘ f from funext fun x => hc s (f x)]
      exact total_post hB' (hf.post (a s).isometry.lipschitzWith)
    refine ⟨D,⟨hD,?_,keep,?_,?_⟩,total⟩
    · intro t
      refine (Sealed.criterion hD.toLocal hD.toLocal (a t).isometry).mpr fun f _ hf => ?_
      rw [total (Thick.post ⟨_,hf⟩ (a t).isometry.lipschitzWith), total ⟨_,hf⟩]
      have bound (s : G) : |B.total (a s ∘ f) patch| ≤ mapArea f patch := by
        rw [← cof]
        exact (BoundaryRecovery.coin (h s)).bound hf
      simpa only [map_mul] using! shift bound t
    · intro ι _ M g _ f _ hf r hr
      let := Fintype.ofFinite ι
      simp only [Form.meshJ,tsum_fintype] at hr ⊢
      simp_rw [face (f := f _) ⟨_,hf _⟩]
      rw [← mean_sum]
      exact (congrArg m (funext hr)).trans (const r)
    · intro _ _ _ _ _ _ _ _ _ _ _ p hp ρ hc hρ f hf r hr
      refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)))
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨ι,_,d,hd,q,-⟩ := FiniteCostEstimates.pieces.{u,u} hp hf (half_pos hε)
      let := Fintype.ofFinite ι
      refine (abs_sub_le _ (∑' j, D.faceJ false 1 (d j)) _).trans ?_
      rw [zero_add, ← add_halves ε]
      refine add_le_add (q (ρ := ρ) (h := id) hD.toLocal
        (fun γ => keep _ (ρ γ).isometry (hc γ) (hρ γ)) LipschitzWith.id hf.eqv) ?_
      rw [abs_sub_comm, ← const r, tsum_fintype]
      simp_rw [face (hd _)]
      rw [← mean_sum, ← mean_sub]
      refine level fun s => ?_
      rw [← hr s]
      simpa only [tsum_fintype] using q hB.toLocal hρ (a s).isometry.lipschitzWith fun γ x =>
        (congrArg (a s) (hf.eqv γ x)).trans (hc γ s (f x))

theorem Polish.of_prerequisites [BoundaryRecovery.{u}] [Comb.{u}] [Mint.{u}] [SurfaceValidity.{u}]
    [DilationBounds.{u,u}] [Sealed.{u,u}] [Scale.{u,u}] [FiniteCostEstimates.{u,u}] : Polish.{u,v} where
  diamond := by
    intro X _ _ _ _ _ _ _ B hB G _ a hw
    obtain ⟨m,const,level,shift⟩ := stationary (G := G)
    obtain ⟨D,h,_⟩ := diamond_total hB a hw const level shift
    exact ⟨D,h⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
