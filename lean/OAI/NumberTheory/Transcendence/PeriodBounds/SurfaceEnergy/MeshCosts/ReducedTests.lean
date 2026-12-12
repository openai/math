module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ClosedTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.TriangleAssignments
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ConformalMeshes
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EnergyEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.Components
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.AssignmentOnMesh

/-!
# Economizing on closed tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

namespace ClosedTests

universe u
variable {ι : Type} {M : Mesh ι}

private lemma two (hc : M.Closed) :
    ∃ N : Mesh (ι × Bool), N.Link M Prod.fst ∧ ∀ e, (N.twin e).1 ≠ e.1 := by
  let t : Edge (ι × Bool) → Edge (ι × Bool) := fun ((i,b),k) =>
    (((M.twin (i,k)).1,!b),(M.twin (i,k)).2)
  have : Function.Involutive t := by rintro ⟨⟨i,b⟩,k⟩; simp [t]
  exact ⟨⟨M.neg ∘ Prod.fst,t,∅,this,fun _ he => he.elim⟩,
    ⟨fun _ => rfl,fun _ => rfl,fun _ => iff_of_false (hc.notMem _) (notMem_empty _)⟩,
    fun _ e => (show ∀ b : Bool, (!b) ≠ b by decide) _ (congrArg Prod.snd e)⟩

variable [ConformalMeshes]

private lemma upgrade [Finite ι] (hc : M.Closed) {g : Cloth ι} (hg : Cloth.Smooth g)
    (r s : ι → ℝ)
    (test : ∀ {ν : Type} [Finite ν]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [ConnectedSpace T]
      {Q : Mesh ν} {k : ν → ι}, Q.Link M k → (∀ e, (Q.twin e).1 ≠ e.1) →
      ∀ {q : ν → ℂ → T}, Q.Realizes (g ∘ k) q →
        (∑' i, r (k i)) = ∑' i, s (k i)) :
    (∑' i, r i) = ∑' i, s i := by
  obtain ⟨N,l,d⟩ := two hc
  obtain ⟨S,_,_,_,p,hp⟩ := ConformalMeshes.realize (l.closed hc) (g := g ∘ Prod.fst)
    (smooth_iff.mpr fun i => smooth_iff.mp hg i.1)
  suffices h : (∑' i : ι × Bool, r i.1) = ∑' i : ι × Bool, s i.1 by
    let := Fintype.ofFinite ι
    simp only [tsum_fintype,Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_add_distrib] at h ⊢
    linarith only [h]
  have k := MetricVelocity.Flakes.facts hp.toPresents
  have := k.discrete
  rw [← k.sum, ← k.sum (fun i => s i.1)]
  refine tsum_congr fun a => ?_
  obtain ⟨Q,_,c⟩ := k.restrict a
  have d' (e) : (Q.twin e).1 ≠ e.1 := by
    intro h
    apply d (e.1.val,e.2)
    rw [c.component.twin e,h]
  have := c.space.2
  exact test (c.component.toLink.trans l) d' (c.realizes hp)

theorem of_prerequisites [CuspComparison.{u}] [Letters.{u}] : ClosedTests.{u} where
  expand {X} _ _ _ _ _ _ _ {b} congr hb := by
    intro ι _ _ _ _ _ _ M g p hp f L hf _
    obtain ⟨k,hk⟩ := Letters.get X
    refine (upgrade hp.closed hp.smooth
      (fun i => M.sign i * b (g i) (f ∘ p i))
      (fun i => M.sign i * k (f ∘ p i)) ?_).trans
      (hk.closed hp f hf (fun _ _ _ => rfl))
    intro ν _ T _ _ _ _ Q j hj d q hq
    obtain ⟨G,hG⟩ := hq.toPresents.desc (hj.fits (hp.fits.comp f))
    have hL : FaceLip L (fun i => G ∘ q i) :=
      fun i => patch_eq (hf (j i)) (hG i).symm
    have := hq.toPresents.compact
    have id := (hb hq G hL (fun _ => ⟨inferInstance,d⟩)).trans
      (hk.closed hq G hL (fun _ _ _ => rfl)).symm
    have sign (i) : M.sign (j i) = Q.sign i := by simp [Mesh.sign,hj.neg]
    refine (tsum_congr fun i => congrArg₂ (· * ·) (sign i)
      (congr (smooth_iff.mp hp.smooth _) (hf (j i)) (hG i).symm)).trans ?_
    exact id.trans (tsum_congr fun i => congrArg₂ (· * ·) (sign i).symm
      (hk.congr ⟨_,hL i⟩ (hG i)))

end ClosedTests

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
