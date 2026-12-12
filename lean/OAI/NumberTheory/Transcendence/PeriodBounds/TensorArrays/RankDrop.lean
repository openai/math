module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Volume
public import OAI.NumberTheory.Transcendence.Schanuel.Subharmonic.Limit

/-!
# Volume through rank drop

*Arithmetic estimates* B, volume rules (archimedean).
A logarithmic value in [-∞,+∞), expressed in ordinary exponential form;
USC together with harmonic comparison is our convention for subharmonicity
in one complex variable (allowing identically -∞). Pluri version via global
USC plus testing all holomorphic disks. We also expose the link to the
fixed-row-count hub limit, and to SubharmonicLimit off rank drop.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Filter Topology
open scoped Classical

namespace Mural

variable {X : Type} [Fintype X]
    (b : VolumeData) (m : PortLayout)

def coat [Nonempty X] (h : ℝ) (A : Matrix X m.port ℂ) : ℝ :=
  b.price.ρ (m.scene (b.hub h) X) (vec A) /
    Real.exp ((h + b.t / 2) * Real.log (Fintype.card X))

def gloss (A : Matrix X m.port ℂ) : ℝ :=
  if s : Surj A then Real.exp ((⟨m,A,s⟩ : Gen X).vol b)
  else 0

end Mural

open Mural
open InnerProductSpace

structure Finish (b : VolumeData) (m : PortLayout) (X : Type) [Fintype X] [Nonempty X] : Prop where
  limit (A : Matrix X m.port ℂ) :
    Tendsto (fun h => coat b m h A) atTop (𝓝 (gloss b m A))
  usc : UpperSemicontinuous (gloss b m (X := X))
  dsh {s : Set ℂ} (A : ℂ → Matrix X m.port ℂ) (hc : ContinuousOn A s)
    (hd : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) (interior s))
    (hs : ∀ z ∈ s, Surj (A z)) :
    SubharmonicLimit (fun z => Real.log (gloss b m (A z))) s
  mp {s : Set ℂ} (hs : IsCompact s) (A : ℂ → Matrix X m.port ℂ) (hc : ContinuousOn A s)
    (hd : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) (interior s))
    {g : ℂ → ℝ} (cg : ContinuousOn g s) (hg : HarmonicOnNhd g (interior s))
    (bd : ∀ z ∈ frontier s, gloss b m (A z) ≤ Real.exp (g z)) :
    ∀ z ∈ s, gloss b m (A z) ≤ Real.exp (g z)

def MuralPSH : Prop :=
  ∀ (b : VolumeData) (m : PortLayout) (X : Type) [Fintype X] [Nonempty X], Finish b m X

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays
