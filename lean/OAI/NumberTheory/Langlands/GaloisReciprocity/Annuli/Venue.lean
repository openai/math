module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Frame
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Ticket
public import OAI.ArithmeticGeometry.Langlands.Marker.Tag.Amp
public import OAI.NumberTheory.Langlands.TiltOfCp

/-!
# Passive venue interface

A venue abstracts the **physical** register needed for price tickets. `admits`
is to indicate a family usable in the joint analytic Jensen test.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.LinearAlgebra.Langlands.MatrixTape OAI.NumberTheory.Langlands.EN

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli

open ArithmeticGeometry.Langlands

structure Venue (p : ℕ) [Fact p.Prime] where
  geo : Geo finiteKit
  admits {A : Type} [Finite A] [Nonempty A] (x : BLine (Tilt p (Cp p))) :
    (Tilt p (Cp p) → State geo (Lab.ofFinite A)) → Prop

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {d : ι → ℕ}
variable {L : Type}

/-- Marker in tape coordinates. -/
def Frame.marker [Field L] (f : Frame p d L) (u : Post d L) (g : AbsGal ℚ_[p]) :
    Marker (Shape d) L :=
  ⟨f.hidden u g, f.exposed u g⟩

variable [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

/-- Passive register state space. -/
abbrev Fixture (V : Venue p) (d : ι → ℕ)
    (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L] (B M : ℕ) :=
  State V.geo (Lab.ofFinite (Fin M → Shape d → Word L B))

/-- Raw ray. -/
def Frame.raw (f : Frame p d L) (V : Venue p) (u : Post d L) (B M : ℕ)
    (g : AbsGal ℚ_[p]) : ℝ → Fixture V d L B M :=
  ((f.marker u g).tag B).amp V.geo M

variable {V : Venue p} {B M : ℕ} {I : Type} [Fintype I]

/-- Valid ticket in a physical venue.

`bundle` ensures exact plate identity for equal actions on a fixed finite test
set. The same raw state on the nonnegative ray then follows directly.
-/
structure Ticket.Ready (t : Ticket (Tilt p (Cp p)) I (Fixture V d L B M))
    (h T : ℝ) (z : I → Tilt p (Cp p)) (δ : I → ℝ) (σ : ℝ)
    (raw : I → ℝ → Fixture V d L B M) (C η cost : ℝ) (g : I → AbsGal ℚ_[p])
    (S : Finset (QpBar p)) :
    Prop extends t.Valid p h T z δ σ raw C η cost where
  dom : ∀ x ∈ t.market.dom, x 0 < pRad p h
  dom_radius : ∀ i, ∀ x ∈ t.market.dom, x 0 = ‖z i‖
  bundle : ∀ i i', (∀ a ∈ S, g i a = g i' a) → t.plate i = t.plate i'
  admits : ∀ j, j ≤ t.market.top → ∀ x ∈ t.market.dom, V.admits x (t.passive j)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli
