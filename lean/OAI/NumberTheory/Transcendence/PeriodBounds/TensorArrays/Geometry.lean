module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.FiniteVolumes
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Spectrum.SingularValues

/-!
# Generator hub limits and geometry

Claims for *Arithmetic estimates* B and *p-adic Schanuel* §7. Prices in ordinary real
(exponential) coordinates; formulas for logarithms and differences
in natural units. Sites specified directly by their vertical coordinates,
e.g. `temperature * step` for cloud step (here single B).
PSH assertions separate.

Adapted from Schanuel.Presentation.VolumeLimit, Schanuel.Presentation.Site, Schanuel.Presentation.Sector, Schanuel.Presentation.Holomorphic
and PadicSchanuel counterpart;
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.Schanuel.Spectrum
open Tensor Tensor.Flat Filter Topology
open scoped Classical

/-- Same generator with all sites moved to zero; cf. Cloud.Borne Gen.folded. -/
abbrev collapse {X : Type} (g : Gen X) : Gen X :=
  ⟨.atom 0 g.portLayout.port, g.mat, g.surj⟩

def breadth {w : Finset ℝ} (hw : w.Nonempty) : ℝ := (w.max' hw - w.min' hw) / 2

structure GeneratorGeometry : Prop where
  /-- Both prices; either hub direction. -/
  face_pos (o : Wheel) {X : Type} [Finite X] [Nonempty X] (g : Gen X) (h : ℝ) :
    0 < o.face g h
  fee_anti (o : Wheel) {X : Type} [Fintype X] (g : Gen X) : Antitone (o.fee g)
  collapse_bound (o : Wheel) {X : Type} [Fintype X] (g : Gen X) :
    ∃ C, ∀ h, |Real.log (o.face g h) - Real.log (o.face (collapse g) h)| ≤ C
  hub_limit (o : Wheel) {X : Type} [Fintype X] (g : Gen X) :
    Tendsto (o.fee g) atTop (𝓝 (o.vol g))
  displaced (o : Wheel) {X : Type} [Fintype X] [Nonempty X] (g : Gen X) (y : ℝ) :
    Tendsto (fun h =>
      Real.log (o.cost (g.portLayout.scene (loc (o.side.sign * h) y) X) (vec g.mat)) -
        o.offset h * Real.log (Fintype.card X))
      atTop (𝓝 (o.vol g))
  excess (y : ℝ) (h : ℝ) (hh : 0 < h) :
    |Real.sqrt (h ^ 2 + y ^ 2) - h| ≤ y ^ 2 / h

  /-- Archimedean, singular value formulas. `stave` witnesses the ordinary
      economy SVD in the stated convention. -/
  stave {X : Type} [Fintype X] [DecidableEq X] (g : Gen X) : Nonempty (LogSVD g.mat)
  singular_price (b : VolumeData) {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (g : Gen X) (s : LogSVD g.mat) (h : ℝ) (hh : 0 ≤ h) :
    Real.log ((Wheel.arch b).face (collapse g) h) =
      (h + b.t / 2) * Real.log (∑ i, Real.exp (b.t * s.pitch i / (h + b.t / 2)))
  singular_volume (b : VolumeData) {X : Type} [Fintype X] [DecidableEq X]
    (g : Gen X) (s : LogSVD g.mat) :
    (Wheel.arch b).vol (collapse g) = b.t / Fintype.card X * ∑ i, s.pitch i
  wire_price (b : VolumeData) (X : Type) [Fintype X] [Nonempty X] (h : ℝ) (hh : 0 ≤ h) :
    Real.log ((Wheel.arch b).face (Gen.wire 0 X) h) =
      (h + b.t / 2) * Real.log (Fintype.card X)

  /-- Generator volume rules. -/
  vol_empty (o : Wheel) {X : Type} [Fintype X] [IsEmpty X] (g : Gen X) : o.vol g = 0
  vol_reindex (o : Wheel) {X Y : Type} [Fintype X] [Fintype Y] (g : Gen X) (e : Y ≃ X) :
    o.vol (g.rows e e.injective) = o.vol g
  vol_push (o : Wheel) {X : Type} [Fintype X] [DecidableEq X]
    (g : Gen X) (M : Matrix X X ℂ) (h : Surj M) :
    o.vol (g.push M h) = o.vol g + o.t / Fintype.card X * Real.log (o.v M.det)
  vol_stack (o : Wheel) {I : Type} [Fintype I] {X : I → Type} [∀ i, Fintype (X i)]
    (g : ∀ i, Gen (X i)) (s : Stamp (fun i => (g i).portLayout))
    {w : Finset ℝ} (hs : s.AllAt w) :
    let p := fun i => (Fintype.card (X i) : ℝ) / Fintype.card (Sigma X)
    o.vol (s.stack g) = ∑ i, p i * o.vol (g i) +
      breadth hs.nonempty * (-∑ i, p i * Real.log (p i))
  vol_prod (o : Wheel) {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (g : Gen X) (g' : Gen Y) :
    o.vol (g.prod g') = o.vol g + o.vol g'
  vol_wire (o : Wheel) (X : Type) [Fintype X] [Nonempty X] (y : ℝ) :
    o.vol (Gen.wire y X) = 0
  vol_pulse (o : Wheel) {X : Type} [Fintype X] [Nonempty X] [DecidableEq X] (L : Layout ℝ X) :
    o.vol (Gen.pulse L) = 0

  width_one (d : Side) {w : Finset ℝ} (hw : w.Nonempty) :
    Tendsto (fun h => width (insert (d.hub h) (w.image wall)) - h) atTop (𝓝 (breadth hw))
  width_two (d : Side) {w : Finset ℝ} (hw : w.Nonempty) :
    Tendsto (fun h =>
        width (insert (d.hub h) (insert (d.flip.hub h) (w.image wall))) - 2 * h)
      atTop (𝓝 0)

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays
