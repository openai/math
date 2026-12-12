module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceLimits
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.RecoveryEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MeshSemicontinuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ConformalMeshes
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EnergyEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SignedBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceRecovery
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.UniformUltralimits

/-!
# Closed totals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped Topology
universe u v

variable {κ : Type u} {X : κ → Type v} [∀ i, MetricSpace (X i)]
  {U : Ultrafilter κ} {o : ∀ i, X i}

lemma PanelConvergence.charge {ι : Type} [Finite ι] {A : ∀ i, ι → ℂ → X i}
    {f : ι → ℂ → UL U o} (h : ∀ j, PanelConvergence (fun i => A i j) (f j))
    {g : Cloth ι} (hg : Cloth.Smooth g) :
    Tendsto (fun i => MeshGluing.charge g (A i)) U (𝓝 (MeshGluing.charge g f)) := by
  let := Fintype.ofFinite ι
  simp only [MeshGluing.charge,tsum_fintype]
  exact tendsto_finsetSum _ fun j _ => (h j).energy (smooth_iff.mp hg j)

variable {B : ∀ i, Form (X i)} {C : Form (UL U o)} {d : (ℂ → UL U o) → ℝ}

private lemma lower (s : FaceLimits B d) (k : FaceRecovery U o) (p : Pitch B C)
    {ι : Type} [Finite ι] {M : Mesh ι} (hc : M.Closed)
    {f : ι → ℂ → UL U o} {L} (hf : FaceLip L f) (h : M.Fits f) :
    signed C M f ≤ ∑' j, M.sign j * d (f j) := by
  obtain ⟨A,ends,hA,t⟩ := k.piece h hf
  apply le_of_add_le_add_left (a := MeshGluing.charge (fun _ _ => 1) f)
  rw [← mesh_eq]
  apply p.closed hc smooth_flat ends hA h
  simp_rw [mesh_eq]
  refine (PanelConvergence.charge t smooth_flat).add ?_
  let := Fintype.ofFinite ι
  simp only [signed,tsum_fintype]
  exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (s.limit (t j))

lemma FaceLimits.letter [∀ i, Space (X i)] [∀ i, CompleteSpace (X i)]
    [WSpace (UL U o)] [CompleteSpace (UL U o)] [CuspComparison.{v}] [AreaApproximation.{max u v}]
    (s : FaceLimits B d) (k : FaceRecovery U o) (p : Pitch B C) (c : Coin C) :
    Letter d where
  bound hf := by
    have ne (i : κ) : Nonempty (X i) := ⟨o i⟩
    obtain ⟨A,t⟩ := k.single ⟨_,hf⟩
    refine AreaApproximation.hit hf fun g hg => le_of_tendsto_of_tendsto (s.limit t).abs (t.energy hg) ?_
    filter_upwards [t.toTow.thick_ev] with i hi
    exact ((as_drop (p.stage i)).bound hi).trans (hi.area_le hg)
  closed {ι} _ _ _ _ _ {M} _ _ hp F {f} _ hf hF := by
    have h := (hp.toPresents.fits_comp F).congr hF
    rw [← c.closed hp F hf hF]
    refine le_antisymm ?_ (lower s k p hp.closed hf h)
    have sign (j) : M.rev.sign j = -M.sign j := by
      cases e : M.neg j <;> simp [Mesh.sign,Mesh.rev,e]
    let := Fintype.ofFinite ι
    simpa only [signed,tsum_fintype,sign,old,neg_mul,Finset.sum_neg_distrib,neg_le_neg_iff]
      using lower s k p hp.closed.rev hf h.rev

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
