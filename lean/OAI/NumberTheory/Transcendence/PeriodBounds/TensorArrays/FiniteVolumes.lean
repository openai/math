module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ModelData
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.GeneratorVolume

/-!
# Wheel: finite volumes

*Arithmetic estimates* B / *p-adic Schanuel* §7.
Light interface to the existing fixed-`B` finite volumes uniformly in the local field.
Compare `OperatorBounds.PriceSystem` and `AmbientLattice` (cloud limit data).

Adapted (modified code) from Schanuel.Presentation.Volume, Schanuel.Presentation.Lattice,
PadicSchanuel.Lattices.GeneratorVolume, PadicSchanuel.Lattices.PresentationLattice and PeriodBounds.OperatorBounds.ModelData;
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice Tensor
open scoped Classical

structure Wheel where
  fire : ValuationType
  t : ℝ
  price : fire.Price t
  side : Side

abbrev PriceSystem.wheel {ι : Type} (C : PriceSystem ι) (i : ι) : Wheel :=
  ⟨C.fire, C.t i, C.price i, C.side i⟩

namespace Wheel

abbrev arch (b : VolumeData) : Wheel :=
  ⟨.arch, b.t, b.price, b.side⟩

abbrev frost [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup] (box : DenseValueField) (b : ValuedVolumeData) : Wheel :=
  ⟨.frost box, b.t, b.price, b.side⟩

@[elab_as_elim]
abbrev split {motive : Wheel → Sort*} (o : Wheel)
    (arch : ∀ b, motive (.arch b))
    (frost : ∀ [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup] box b, motive (.frost box b)) : motive o :=
  ValuationType.rec (motive := fun f => ∀ p, motive ⟨f, o.t, p, o.side⟩)
    (fun p => arch ⟨_, p, _⟩)
    (fun box p => frost box ⟨_, p, _⟩) o.fire o.price

variable (o : Wheel) {X : Type}

abbrev opp : Wheel := { o with side := o.side.flip }
abbrev v := o.fire.v

lemma t_pos : 0 < o.t := by
  induction o using Wheel.split
  · exact VolumeData.tpos _
  · exact ValuedVolumeData.tpos _

@[simp] lemma opp_opp : o.opp.opp = o := by simp [opp]

/-- Correcting term per log dimension in the hub volume. -/
def offset (h : ℝ) : ℝ :=
  match o.fire with
  | .arch => h + o.t / 2
  | @ValuationType.frost _ _ => h

def cost [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → ℂ) : ℝ :=
  o.fire.cost o.price L x

/-- Raw (exponential) price. -/
def face [Finite X] (g : Gen X) (h : ℝ) : ℝ :=
  if _ : Nonempty X then o.cost (g.portLayout.scene (o.side.hub h) X) (vec g.mat) else 0

variable [Fintype X]

/-- Prelimit expression, zero for no rows. -/
def fee (g : Gen X) (h : ℝ) : ℝ :=
  Real.log (o.face g h) - o.offset h * Real.log (Fintype.card X)

/-- Volume per dimension. -/
def vol (g : Gen X) : ℝ := ⨅ h, o.fee g h

def total (g : Gen X) : ℝ := Fintype.card X * o.vol g

/-- Total volume of a PP presentation. -/
def tally (p : PP X) : ℝ := o.total p.gen - o.total p.cond

lemma vol_arch (b : VolumeData) (g : Gen X) : (arch b).vol g = g.vol b := rfl
lemma vol_frost [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup] (box : DenseValueField) (b : ValuedVolumeData) (g : Gen X) :
    (frost box b).vol g = g.volₚ b := rfl

end Wheel
end OAI.NumberTheory.Transcendence.PeriodBounds
