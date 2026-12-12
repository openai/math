module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceLimits
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.RecoveryEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MeshPrimitive
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EnergyEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FormPreservation
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.LiftedIsometries
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceRecovery
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceStability
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.UniformUltralimits

/-!
# From facewise convergence to LimitBounds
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
  {B : ∀ i, Form (X i)} {D D' : Form (UL U o)}

lemma FaceLimits.congr {d e : (ℂ → UL U o) → ℝ} (s : FaceLimits B d)
    (eq : ∀ f, Thick f → e f = d f) : FaceLimits B e where
  limit h := by rw [eq _ h.toTow.thick]; exact s.limit h
  lsc h b _ hg := by rw [eq _ h.thick]; exact s.lsc h b hg

variable [∀ i, Space (X i)] [CompleteSpace (UL U o)] [Sealed.{max u v,max u v}]

lemma WeakStability.iff_mapsTo (s : WeakStability B D) (k : FaceRecovery U o)
    (hD : D.Local) (h' : D'.Local) :
    WeakStability B D' ↔ D.MapsTo D' id := by
  constructor
  · intro s'
    refine (Sealed.criterion hD h' isometry_id).mpr ?_
    intro f L hf
    obtain ⟨A,h⟩ := k.single ⟨_,hf⟩
    exact tendsto_nhds_unique (s'.total h.toTow good_one (h.energy good_one))
      (s.total h.toTow good_one (h.energy good_one))
  · intro e ι _ M g A f hg h he
    have : signed D' M f = signed D M f :=
      tsum_congr fun j => congrArg _ (total_post e (h.tow j).thick)
    rw [this]
    exact s M hg h he

variable [Scale.{v,v}] [Scale.{max u v,max u v}]

lemma FaceLimits.burns (s : FaceLimits B (old D)) (k : FaceRecovery U o) (hD : D.Local) :
    LimitBounds B D where
  smolders := by
    intro ι _ M g A f hg h he
    let := Fintype.ofFinite ι
    simp only [signed,tsum_fintype]
    exact tendsto_finsetSum _ fun j _ =>
      tendsto_const_nhds.mul (s.limit (k.simultaneous h hg he j))
  lsc {ι} _ M _ hg _ _ h := by
    let := Fintype.ofFinite ι
    simp only [Form.meshJ,tsum_fintype]
    choose r le lim using fun j => s.lsc (h.tow j) (M.neg j) (smooth_iff.mp hg j)
    exact ⟨∑ j, r j, Finset.sum_le_sum (fun j _ => le j),
      tendsto_finsetSum _ fun j _ => lim j⟩
  preserves {a b} ha hm hb := by
    have iso := Carries.isometry hb ha
    refine (Sealed.criterion hD hD iso).mpr ?_
    intro f L hf
    obtain ⟨A,h⟩ := k.single ⟨_,hf⟩
    have h' : PanelConvergence (fun i => a i ∘ A i) (b ∘ f) := {
      lip := by
        obtain ⟨_,lip⟩ := h.lip
        exact ⟨_,lip.mono fun i hi => (ha i).lipschitzWith.comp_lipschitzOnWith hi⟩
      point z hz := hb _ _ (h.point z hz)
      energy hg := by
        simp_rw [energy_post iso, fun i => energy_post (ha i)]
        exact h.energy hg
    }
    exact tendsto_nhds_unique (s.limit h')
      ((s.limit h).congr' (h.toTow.thick_ev.mono fun i hi => (total_post (hm i) hi).symm))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
