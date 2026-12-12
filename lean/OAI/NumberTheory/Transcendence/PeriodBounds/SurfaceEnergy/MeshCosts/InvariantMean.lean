module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MeshPrimitive
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DensityRefinement
import OAI.NumberTheory.Transcendence.Schanuel.Places.Invariance

/-!
# Averaging primitives via a mean on bounded functions

Using Mint.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Places
universe u v

variable {G : Type v}

/-- Bound preserving on bounded functions. -/
def Level (m : (G → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ ⦃f : G → ℝ⦄ ⦃c : ℝ⦄, (∀ s, |f s| ≤ c) → |m f| ≤ c

lemma stationary [CommMonoid G] :
    ∃ m : (G → ℝ) →ₗ[ℝ] ℝ,
      (∀ c : ℝ, m (fun _ => c) = c) ∧ Level m ∧
      ∀ ⦃f⦄ ⦃c⦄, (∀ s, |f s| ≤ c) → ∀ t, m (fun s => f (s*t)) = m f := by
  obtain ⟨m,hm,hn⟩ := Stationary.invariant (Additive G)
  change (G → ℝ) →ₗ[ℝ] ℝ at m
  change m (fun _ => 1) = 1 at hm
  have const (c : ℝ) : m (fun _ => c) = c := by
    simpa [hm] using mean_const_mul m c (fun _ => 1)
  have le {f : G → ℝ} {c} (hf : ∀ s, |f s| ≤ c) : m f ≤ c := by
    rw [← const c, ← sub_nonneg, ← mean_sub]
    refine (hn ⟨2*c, ?_⟩).1 fun s => sub_nonneg.mpr (abs_le.mp (hf s)).2
    intro s; exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp (hf s)).1, (abs_le.mp (hf s)).2])
  refine ⟨m, const, fun f _ hf => abs_le'.mpr ⟨le hf, ?_⟩, fun f c hf t => ?_⟩
  · rw [← mean_neg]
    exact le fun s => (abs_neg _).trans_le (hf s)
  · simp_rw [mul_comm _ t]
    exact (hn ⟨c, hf⟩).2 t

lemma gem [BoundaryRecovery.{u}] [Comb.{u}] [Mint.{u}] [SurfaceValidity.{u}]
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {C : G → Form X} (h : ∀ s, (C s).Valid)
    {m : (G → ℝ) →ₗ[ℝ] ℝ}
    (const : ∀ c : ℝ, m (fun _ => c) = c) (level : Level m) :
    ∃ D : Form X, D.Valid ∧ ∀ ⦃f⦄, Thick f → old D f = m (fun s => old (C s) f) := by
  have k s := BoundaryRecovery.coin (h s)
  let b f := m (fun s => old (C s) f)
  have hL : Letter b := by
    refine ⟨fun hf => level (fun s => (k s).bound hf), ?_⟩
    intro ι _ _ _ _ _ M g _ hp F f _ hf hF
    let := Fintype.ofFinite ι
    rw [← const ((SurfaceEnergy.cost F).toReal - MeshGluing.charge g f)]
    simp only [tsum_fintype,b,← mean_const_mul,← mean_sum]
    exact congrArg m (funext fun s => by
      simpa [tsum_fintype] using (k s).closed hp F hf hF)
  have hS : Stays b := by
    intro n f hf
    simp only [shower,b,← mean_sum]
    exact congrArg m (funext fun s => Comb.stays (k s).toLocal n f hf)
  obtain ⟨D,hD,e⟩ := Mint.make hL
  exact ⟨D,SurfaceValidity.valid hD, fun _ => e hS _⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
