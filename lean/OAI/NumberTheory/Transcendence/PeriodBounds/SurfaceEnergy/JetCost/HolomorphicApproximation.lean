module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.DiskInterpolation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.EnergyJets

/-!
# Uniform approximation of interpolating disks by holomorphic outputs

A levelled-up version of OAI.NumberTheory.Transcendence.Schanuel.Disk's pad results.

Here `Breeze` asserts this at finite amplification stages, allowing
exactly the mask for further padding. Given also interleaving control
on the input (relative to some fixed but otherwise arbitrary state),
we retain this control on the output (relative to a metrically nearby
state), up to an arbitrarily small slack (`strip`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Presentation CAT Circuit ShiftedLattice Disk Filter Topology

variable {ι : Type} {b : ChargeScale ι}

def Through (z : ι → ℂ) : Prop := ∀ i, ‖z i‖ ≤ 1

section
variable [OperatorBounds]

/-- A pad with a certified source presentation, usable at all
evaluation sequences on the closed disk. `agrees` identifies each
value in Hall with the corresponding raw output. -/
structure Vane (s : ι → Side) (p : ∀ i, Thermal (b.t i)) (A : Safe b.arch) where
  pad : Disk.Pad (b.env s p) A.post
  comparable : ∃ C, ∀ i, pad.src.bulk i ≤ C * A.bulk i
  source : Hall (.arch b s p) (pad.src.toReg.safe b.arch)
  good : AmbientLattice.Good source.val
  source_eq : source.toCell = pad.x
  out : (ι → ℂ) → Hall (.arch b s p) A
  agrees {z} (hz : Through z) : (out z).toCell = pad z

namespace Vane

variable {s : ι → Side} {p : ∀ i, Thermal (b.t i)}
variable {A B : Safe b.arch}

def turn (v : Vane s p A) (g : A ⇝ B) {r : ℝ}
    (h : BoundedSurj b.climate A B g.mat r) : Vane s p B where
  pad := v.pad.gate g.toDoor h
  comparable := by rw [← g.twist.bulk_eq]; exact v.comparable
  source := v.source
  good := v.good
  source_eq := v.source_eq
  out z := run g (v.out z)
  agrees hz := by rw [Zone.toCell_run, v.agrees hz]; rfl

def assoc {D : Safe b.arch} (v : Vane s p ((A ◇ B) ◇ D)) :
    Vane s p (A ◇ B ◇ D) :=
  v.turn assocG (boundedSurj_assoc A.post B.post D.post)

@[simp]
lemma assoc_out {D : Safe b.arch} (v : Vane s p ((A ◇ B) ◇ D)) (z) :
    v.assoc.out z = run assocG (v.out z) := rfl

end Vane
end

/-- Auxiliary jet register for slice width δ. -/
abbrev jetAxis (b : ChargeScale ι) (δ : ℝ) : Safe b.arch :=
  (pmodes b.climate (JetWidths.slice b.climate δ)).toReg.safe b.arch

/-- Mask supports jet slices (up to dimension-preserving reindexing). -/
def HasAxes (U : Mask (Safe b.arch)) : Prop :=
  ∀ δ, 0 < δ → ∃ Y : Safe b.arch, U.ok Y ∧ Y.toFrame.dim = (jetAxis b δ).toFrame.dim

/-- May use a second mask explicitly for padding. -/
structure DiskApproximationData [OperatorBounds] [Stabilize.{1,1}] (s : ι → Side) (p : ∀ i, Thermal (b.t i))
    (S U : Mask (Safe b.arch)) : Prop where
  narrower : U ≤ S
  axes : HasAxes U
  admits {A} (x : AuxiliaryCompletion (.arch b s p) S A) :
    (gallery (.arch b s p)).Admits U (lobby _) x.view

section
variable [InterpolationSystem] {s : ι → Side} {p : ∀ i, Thermal (b.t i)}
variable {S : Mask (Safe b.arch)} [Mask.Full S] {A Y : Safe b.arch}

def Shadows (v : Vane s p (A ◇ Y)) (u : C(Circle, AuxiliaryCompletion (.arch b s p) S A)) (ε : ℝ) : Prop :=
  ∀ {z : ι → ℂ}, Through z → ∀ {ζ : ℂ}, Tendsto z b.U (𝓝 ζ) →
    dist (AuxiliaryCompletion.put S (v.out z)) (CAT.fill u ζ ⊠ AuxiliaryCompletion.o _ _ _) ≤ ε

structure UniformDiskApproximation (U : Mask (Safe b.arch))
    (u : C(Circle, AuxiliaryCompletion (.arch b s p) S A)) (ε : ℝ) : Prop where
  disk : ∃ (Y : Safe b.arch) (v : Vane s p (A ◇ Y)), U.ok Y ∧ Shadows v u ε
  strip (x : AuxiliaryCompletion (.arch b s p) S A) {R} (h : ∀ z, Strip (u z) x R) :
    ∃ (Y : Safe b.arch) (v : Vane s p (A ◇ Y)) (d : Hall (.arch b s p) (A ◇ Y)),
      U.ok Y ∧ Shadows v u ε ∧
      AmbientLattice.Good d.val ∧ (∃ c, Strip d (hallO _ _) c) ∧
      dist (AuxiliaryCompletion.put S d) (x ⊠ AuxiliaryCompletion.o _ _ _) ≤ ε ∧
      ∀ {z}, Through z → Strip (v.out z) d (R + ε)

end

class Breeze : Prop where
  sky : InterpolationSystem
  axes {ι : Type} {b : ChargeScale ι} (S : Mask (Safe b.arch)) [Mask.Full S] : HasAxes S
  law {ι : Type} {b : ChargeScale ι} {s : ι → Side} {p : ∀ i, Thermal (b.t i)}
    [InterpolationSystem] {S : Mask (Safe b.arch)} [Mask.Full S] {A : Safe b.arch}
    {U : Mask (Safe b.arch)} (f : DiskApproximationData s p S U)
    (u : C(Circle, AuxiliaryCompletion (.arch b s p) S A)) {ε : ℝ} (h : 0 < ε) :
    UniformDiskApproximation U u ε

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
