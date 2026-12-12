module

public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# A base with an affine space chart

Part of EtalePackets (sheet backing; *Arithmetic estimates* §§2,4; *p-adic Schanuel* §6). This adapts earlier OpenAI proofs using Lean and Mathlib.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.EtalePackets

open AlgebraicGeometry CategoryTheory

structure Nest (σ : Type) (E : Type) [Field E] where
  Y : Scheme.{0}
  proj : Y ⟶ Sp E
  inc : Sp (MvPolynomial σ E) ⟶ Y
  [imm : IsOpenImmersion inc]
  comm : inc ≫ proj = Sp.map MvPolynomial.C

attribute [instance] Nest.imm

namespace Nest

variable {σ E F : Type} [Field E] (N : Nest σ E) [Field F]

/-- Affine point. -/
def mkPt (φ : E →+* F) (a : σ → F) : N.Y.pt F :=
  N.inc.pt (Sp.pt (MvPolynomial.eval₂Hom φ a))

variable {T : Scheme.{0}} (f : T ⟶ N.Y)

/-- Inverse image of a disk. -/
def over (φ : E →+* F) (D : Set (σ → F)) : Set (T.pt F) :=
  {t | ∃ a ∈ D, f.pt t = N.mkPt φ a}

/-- A set of points above the disk (or bigger), covering it. -/
def Covers (φ : E →+* F) (D : Set (σ → F)) (S : Set (T.pt F)) : Prop :=
  ∀ a ∈ D, ∃ t ∈ S, f.pt t = N.mkPt φ a

/-- The affine base. -/
def plane (σ E : Type) [Field E] : Nest σ E where
  Y := Sp (MvPolynomial σ E)
  proj := Sp.map MvPolynomial.C
  inc := 𝟙 _
  comm := Category.id_comp _

end Nest

end OAI.NumberTheory.Transcendence.PeriodBounds.EtalePackets
