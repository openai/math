module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.HolePlacement
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.CenterData
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SmoothMetrics
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.DyadicRefinement
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Calibration
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.TentBound
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.GluingBound
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Penalty

/-!
# Tariffs

Turning fees on surfaces into a bookkeeping unit for reflection.
Given an intrinsic formula for hole profiles depending only on a
triangle's orientation and coframe, we get a tariff on sewings.
It sums across components. Via `CyclicCoordinates`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal
universe u

open Bobbin

-- Via FieldRecovery for the same choice.
lemma recipe_width_pos : 0 < Real.log 16 := FieldRecovery.widening_pos

abbrev Formula := Bool → (ℂ → Op) → ℂ → ℂ

/-- Admissible coframe. -/
def Tone (K : ℝ) (g : ℂ → Op) : Prop :=
  MeshCosts.Good g ∧ ∀ z ∈ patch, ‖g z‖ ^ 2 ≤ K * (g z).det

def Tuned {ι : Type} (K : ℝ) (g : Cloth ι) : Prop := ∀ i, Tone K (g i)

structure Profile (A c : ℝ) (b : Bool) (g : ℂ → Op) (r : ℂ → ℂ) : Prop where
  tiny : Tiny A c r
  issued : Issued (Real.log 16) b g r

structure Recipe (K A c : ℝ) (R : Formula) : Prop where
  one : 1 ≤ K
  eight : 8 ≤ A
  small : c ∈ Ioc (0:ℝ) 1
  profile (b : Bool) {g} (hg : Tone K g) : Profile A c b g (R b g)

variable {ι κ : Type} {M : Mesh ι} {g : Cloth ι}
  {K A c : ℝ} {R : Formula}

lemma tuned (hg : g.Smooth) (hb : g.Bounded K) : Tuned K g :=
  fun i => ⟨MeshCosts.smooth_iff.mp hg i,hb i⟩

lemma Tuned.smooth (hg : Tuned K g) : g.Smooth := MeshCosts.smooth_iff.mpr fun i => (hg i).1

lemma Tuned.bound (hg : Tuned K g) : g.Bounded K := fun i => (hg i).2

lemma Tuned.refine (hg : Tuned K g) (n : ℕ) : Tuned K (loom g n) :=
  tuned (hg.smooth.loom n) (hg.bound.loom n)

lemma recipes [MeshCosts.ConformalMeshes] [CenterData] [FixedHoles] (hK : 1 ≤ K) :
    ∃ A ≥ (8:ℝ), ∃ R : ℝ → Formula,
      ∀ᶠ c in 𝓝[>] (0:ℝ), Recipe K A c (R c) := by
  obtain ⟨_,A,_,ha,t⟩ := CenterData.hosts (Nat.card Bool * 3) hK
  refine ⟨A,ha, fun c b g => Classical.epsilon (Profile A c b g), ?_⟩
  filter_upwards [t, Ioc_mem_nhdsGT zero_lt_one] with c inn hc
  refine ⟨hK,ha,hc,fun b v hv => Classical.epsilon_spec ?_⟩
  let f : Cloth Bool := fun _ => v
  have hf : Tuned K f := fun _ => hv
  obtain ⟨S,s,tc,surf,p,hp⟩ := MeshCosts.ConformalMeshes.realize (Mesh.closed_pair b) hf.smooth
  let := hp.toPresents.metric zero_lt_one
  obtain ⟨P,r,_,_,hs,ht⟩ := inn hp (Mesh.bounded _) hf.bound rfl
  refine ⟨_,ht false,?_⟩
  have h : Issued _ _ _ _ := packed hp hs false
  simp only [Mesh.neg_pair, Bool.xor_false] at h
  exact @h

def pour (R : Formula) (M : Mesh ι) (g : Cloth ι) (i : ι) : ℂ → ℂ :=
  R (M.neg i) (g i)

lemma Recipe.pack (hR : Recipe K A c R) (M : Mesh ι) (hg : Tuned K g) :
    Pack g (Real.log 16) (pour R M g) M.neg :=
  fun i => (hR.profile _ (hg i)).issued

/-- Transport ingredients for tariff via token.
This assembly helper node supplies the ingredients rather than one particular
transport action. For realization invariance (`HolePlacement`) use the step
itself, on `Stitching` and `Charge`. -/
class MeshEnergyBounds : Prop where
  stitching : Stitching
  weaver : WeakCalculus.EdgeCharts
  treaty : FixedHoles

variable [Finite ι] [Finite κ]

def tariff {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    (R : Formula) (M : Mesh ι) (g : Cloth ι) (a : ι → X) : ℝ :=
  token g (Real.log 16) (pour R M g) a M

variable {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X] [Charge.{u}] [MeshEnergyBounds]

-- Build the invariance proof via the step as discussed.
attribute [local instance] MeshEnergyBounds.weaver MeshEnergyBounds.treaty MeshEnergyBounds.stitching HolePlacement.of_prerequisites

lemma tariff_eq
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] {p : ι → ℂ → S}
    {P : ι → Port S} (hp : M.Realizes g p)
    (hs : ∀ i, Sits (Real.log 16) (pour R M g i) (p i) (P i))
    (a : ι → X) :
    tariff R M g a = fee P a :=
  (fees hp recipe_width_pos hs a).2

lemma tariff_split [MeshCosts.ConformalMeshes] (hR : Recipe K A c R)
    (hM : M.Closed) (hg : Tuned K g)
    {τ : Type} [Finite τ]
    {N : κ → Mesh τ} {e : κ → τ → ι}
    (he : ∀ j, (N j).Component M (e j))
    (bij : Function.Bijective (Function.uncurry e)) (a : ι → X) :
    tariff R M g a = ∑' j, tariff R (N j) (g ∘ e j) (a ∘ e j) := by
  unfold tariff
  refine ((blocks hM hg.smooth recipe_width_pos he
    (bij.comp (Equiv.sigmaEquivProd ..).bijective) a).2 (hR.pack _ hg)).trans ?_
  refine tsum_congr fun j => ?_
  have eq : pour R (N j) (g ∘ e j) = pour R M g ∘ e j := by
    funext i
    rw [pour,← (he j).neg]
    rfl
  rw [eq]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
