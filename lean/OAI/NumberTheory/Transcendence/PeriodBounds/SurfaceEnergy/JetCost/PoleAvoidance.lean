module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.AmplifiedTransport

/-!
# Meromorphic transport: pole margin variant

Also covering an interpretation with pole divisor required
to avoid slightly enlarged **translated** disks (amounts of enlargement
needn't be uniform or given). We state using only points of
overlap of original and translated disks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Presentation Circuit Supply Filter Topology

variable {ι J X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

def Avoid (P : J ⊕ J → Port X) (D : X → ℕ) (δ η : ℂ) : Prop :=
  ∀ (j : J ⊕ J) (z : ℂ), ‖z‖ < 1 → ‖z - Sum.elim (fun _ => δ) (fun _ => η) j‖ < 1 →
    D (MeromorphicJets.place (P j) z) = 0

structure Fair (P : J ⊕ J → Port X) {b : ChargeScale ι} {A : Safe b.arch} (U V : J → AdmissibleGate A A)
    {l m : ι → ℕ+} (T : TransferMatrix A.post l m) : Prop where
  legal : Legal P
  input (j : J) : Rotates (U j).toDoor
  output (j : J) : Rotates (V j).toDoor
  left : Sized b.climate l
  right : Sized b.climate m
  norm : ∃ r, Fare b.climate T r
  realizes : ∃ (D : X → ℕ) (δ η : ι → ℂ),
    (Function.support D).Finite ∧ Tendsto δ b.U (𝓝 0) ∧ Tendsto η b.U (𝓝 0) ∧
    ∀ᶠ i in b.U, Avoid P D (δ i) (η i) ∧ MeromorphicJets.MovingCenters P D (δ i) (η i)
      (fun j => (U j).mat i) (fun j => (V j).mat i) (T i)

def PoleAvoidance : Prop :=
  ∃ _ : InterpolationSystem, ∀
    {ι : Type} {b : ChargeScale ι} {s : ι → Side} {p : ∀ i, Thermal (b.t i)}
    {S : Mask (Safe b.arch)} [Mask.Full S]
    (L : Nook (.arch b s p) S) (I : L.D → Type 1)
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsSurface X] [CompactSpace X]
    {J : Type} [Finite J] [Nonempty J] {P : J ⊕ J → Port X}
    {A : Safe b.arch} {U V : J → AdmissibleGate A A}
    {l m : ι → ℕ+} {T : TransferMatrix A.post l m},
    Fair P U V T → Crossing (I := I) P U V T

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
