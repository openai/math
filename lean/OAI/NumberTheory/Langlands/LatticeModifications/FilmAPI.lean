module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.View
public import OAI.NumberTheory.Langlands.LatticeModifications.Delta
public import OAI.NumberTheory.Langlands.LatticeModifications.Sash.Gap
public import OAI.NumberTheory.Langlands.BL.Model

/-!
# Contact film

Glue a contact view and mask assembly at the level of a single
positive section value. Assignment:

* The ambient is a formal bundle B. Section displacement data
  (possibly charged) consists of baseline lattice M, and lattice
  L(a,j,t) for each mask, aperture, depth.
* Pressure properties at law b and mask area μ are the separate
  assertion `View M L μ b`, incorporating elementary clipping, joins,
  rank bound and full cost law. The latter two on the aperture
  interval of b. We work here in positive effective dimension (zero
  rate at aperture zero).
* For aperture j, mask Ω, take the contribution to the contact cut
  Δ from the baseline M (its bundle of windows). The meaning of Δ
  at each window: assembly with respect to the slit kernels, rate
  w * area * B(j). The assembly criteria also characterize this cut.
  Its definition **doesn't depend on a price law**.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open BL
open scoped Ac

variable {C : Ac} [Abel C] [Tau C] {B D E : FB C}

/-- Displacement data. -/
structure Film (A : Type*) (B : FB C) where
  M : BL B
  L : A → ℝ → ℝ → BL B

/-- A window of a baseline lattice in a tube. -/
def Sash.window (M : BL B) (w : ℝ) : Sash B :=
  Sash.of M (M.move (-w))

namespace Film
open Pane
variable [Measured C]
variable {A : Type*} (p : Film A B)

/-- Slit kernel lattice. -/
def ker (j w : ℝ) (a : A) : BL B := slit p.M (p.L a) j w

/-- The kernel subobject on a window. -/
def cut (j w : ℝ) (a : A) : Sb (win w p.M.model) :=
  (Sash.window p.M w).cut (p.ker j w a)

variable [GeneralizedBooleanAlgebra A]

/-- Contact cut with its contributions on Ω. -/
def delta (Ω : A) (j : ℝ) : DeltaData A p.M.model :=
  collectBundle Ω (p.cut j)

/-- The contact assembly assertion at (Ω,j) and a mask rate. -/
abbrev Collects (Ω : A) (j : ℝ) (ν : A → ℝ) :=
  BundleAssembly Ω (p.cut j) ν (p.delta Ω j).β

abbrev View (μ : A → ℝ) (b : Law) := Pane.View p.M p.L μ b

end Film

open Pane

/-- Interface conclusion. -/
def CollectsFilms (C : Ac) [Abel C] [Tau C] [Measured C] : Prop :=
  ∀ {B : FB C} {A : Type} [GeneralizedBooleanAlgebra A]
    (p : Film A B) (μ : A → ℝ) (b : Law), p.View μ b →
    ∀ Ω j, b.ok j → p.Collects Ω j (fun a => μ a * b.B j)

end OAI.NumberTheory.Langlands.LatticeModifications
