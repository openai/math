module

public import OAI.NumberTheory.Transcendence.Schanuel.Disk.Gauge
public import OAI.NumberTheory.Transcendence.Schanuel.Disk.Supports
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellAction
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellGeometry
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Interpolation
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.CenterMap
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Stable
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk

/-!
# Stabilized disk interpolation (assembly specification)

For Schanuel's conjecture.

Assert that on stabilized states in any hot cloud (`AtHeat`) we have:

* W interpolation (`WSpace` and `DiskSpace`);
* monoidal compatibility (`PreservesInterpolation`);
* order compatibility (`WOrder`);
* gauge inequality (`Gauge`);
* disk supports by holomorphic outputs (`HasPads`).

`HasSystem` below, the existence proposition, is an assembly node. Import this
module and assume

    [Sound] [HasCellAction] [Stabilize.{1,1}] [HasSystem] [AtHeat W]

to get the structure and properties as instances.
-/

public noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Disk

open Presentation Circuit CAT ShiftedLattice
open Filter Topology Metric

variable {ι : Type}
local notation "𝔻" => closedBall (0 : ℂ) 1

/-- We construct disk interpolation for envs where temperature is the
vanishing scale. -/
class AtHeat (W : Env ι) : Prop where
  temp_eq : W.t = W.eps

section
variable [Sound] [HasCellAction] [Stabilize.{1,1}]

/-- Support property for a W disk `g` bounded by shifts ±`L` of `d`.
Given any positive tolerance, get a pad `S` on a register with a spectator.

1. Pad is bounded by shifts ±`2L` of a fixed cell.
2. At center it approximates volume from below.
3. On the interior, the squared-distance error is controlled by volume
   defect times `8L`, plus tolerance. This estimate holds also for variable
   arguments if their limit is interior. -/
class HasPads (W : Env ι) [∀ A, WSpace (Stable (Cell W) A)] : Prop where
  obtain_pad {A : ThermalReg W.thermalScale} {g : ℂ → Stable (Cell W) A} (hg : WHolo g 𝔻)
    {d : Stable (Cell W) A} {L : ℝ} (hL : 1 ≤ L) (hd : ∀ z ∈ 𝔻, Strip (g z) d L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : ThermalReg W.thermalScale) (b : Cell W B) (S : Pad W (A ◇ B)) (F : Cell W (A ◇ B)),
      (∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Strip (S z) F (2 * L)) ∧
      vol (g 0 ⊠ Stable.pure b) - ε ≤ vol (S 0) ∧
      ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → ∀ ζ : ℂ, ‖ζ‖ < 1 → Tendsto z W.U (𝓝 ζ) →
        dist (Stable.pure (S z)) (g ζ ⊠ Stable.pure b) ^ 2 ≤
          8 * L * (vol (g ζ ⊠ Stable.pure b) - vol (S z)) + ε

export HasPads (obtain_pad)

/-- Interpolation structure on the stabilization. -/
structure System (W : Env ι) where
  [space : ∀ A, WSpace (Stable (Cell W) A)]
  disk : ∀ A, DiskSpace (Stable (Cell W) A)
  order : ∀ A, WOrder (Stable (Cell W) A)
  wet : PreservesInterpolation (Stable (Cell W))
  gauge : Gauge (Stable (Cell W))
  pads : HasPads W

end

/-- Assembly node for disk interpolation. -/
class HasSystem : Prop where
  exists_system [Sound] [HasCellAction] [Stabilize.{1,1}]
    {ι : Type} (W : Env ι) [AtHeat W] : Nonempty (System W)

section
variable [Sound] [HasCellAction] [Stabilize.{1,1}] [HasSystem]

def system (W : Env ι) [AtHeat W] : System W :=
  (HasSystem.exists_system W).some

variable {W : Env ι} [AtHeat W] {A : ThermalReg W.thermalScale}
instance : WSpace (Stable (Cell W) A) := (system W).space A
instance : DiskSpace (Stable (Cell W) A) := (system W).disk A
instance : WOrder (Stable (Cell W) A) := (system W).order A
instance : PreservesInterpolation (Stable (Cell W)) := (system W).wet
instance : Gauge (Stable (Cell W)) := (system W).gauge
instance : HasPads W := (system W).pads
end

instance {w : ThermalScale ι} {X : ThermalReg w → Type*}
    [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [∀ A, CAT.Space (X A)]
    [Anchor X] [∀ A, WSpace (X A)] [PreservesInterpolation X] [Gauge X] :
    Gauge (CoreState X) :=
  Gauge.of_map (fun _ => CoreState.val) (fun _ => CoreState.isometry_val)
    (fun _ => CoreState.wMap_val) (by intros; rfl)

/-! ## Volume harmonicity

An immediate accompaniment to the API. This does not use the support or
gauge properties. In fact even just `WSpace` suffices for the result about
`fill`.
-/

open InnerProductSpace MeasureTheory
variable {X : Type*} [Lattice X] [Book X] [MetricSpace X] [Priced X] [WSpace X]

private theorem harmonic_vol_of_eq {u : C(Circle, X)} {g : ℂ → X}
    (hg : Set.EqOn g (fill u) 𝔻) :
    HarmonicContOnCl (fun z => vol (g z)) (ball 0 1) := by
  let f (z : ℂ) := vol (g z)
  have hc : ContinuousOn f (sphere 0 1) := continuous_vol.comp_continuousOn
    (((continuousOn_fill u).congr hg).mono sphere_subset_closedBall)
  have h : poisson f 0 1 = f := by
    funext z
    by_cases hz : z ∈ ball 0 1
    · rw [poisson_eq_move_avg hz hc, avg_eq_integral_one]
      unfold f
      rw [hg (ball_subset_closedBall hz), fill_eq hz, vol_wCenter]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      change vol (g (discMove.circle z hz p)) = _
      rw [hg (sphere_subset_closedBall (discMove.circle z hz p).property), fill_circle]
      rfl
    · exact ite_eq_right hz
  exact show HarmonicContOnCl f _ from h ▸ poisson.harmonicContOnCl hc

theorem harmonic_fill (u : C(Circle, X)) :
    HarmonicContOnCl (fun z => vol (fill u z)) (ball 0 1) :=
  harmonic_vol_of_eq (u := u) (fun _ _ => rfl)

theorem harmonic_vol {g : ℂ → X} (hg : WHolo g 𝔻) :
    HarmonicContOnCl (fun z => vol (g z)) (ball 0 1) :=
  let u : C(Circle, X) := ⟨_, hg.continuousOn.comp_continuous continuous_subtype_val
    (fun z => sphere_subset_closedBall z.property)⟩
  harmonic_vol_of_eq (hg.eq_fill u (fun _ => rfl))

end OAI.NumberTheory.Transcendence.Schanuel.Disk
