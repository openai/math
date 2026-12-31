module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Ops
public import OAI.NumberTheory.Langlands.FundamentalCurve.FppfClosed
public import Mathlib.Data.Matrix.Basic

/-!
# Fppf-closed states

Boundary API for obtaining fppf-closed tests by matrix adjunctions.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
open scoped Cardinal

universe u
variable {k W : Type u} [CommRing k] {P : Pool W} {M : Type u} {m : M → Model k P}

variable (B : Stage m)

/-- Hypotheses for matrix adjunctions: a size bound and a way to place a matrix algebra. -/
structure MatrixRoom : Prop where
  small : #B.env ≤ P.κ
  place (n : ℕ) : ∃ c : Token m, ∀ i, B.color i = c →
    Nonempty (Matrix (Fin (n+1)) (Fin (n+1)) k →ₐ[k] B.envWord {i})

/-- One can pass to an fppf-closed state after an injection of rows. -/
def CanClose : Prop :=
  ∀ A : B.State, ∃ (p : B.Rows) (A' : B.State), A.Places p A' ∧ FppfClosed A'.R

variable {B}

/-- Ring supported on a set of columns. -/
def State.part (A : B.State) (S : Set P.I) : Subalgebra k A.R :=
  (B.envOn S).comap A.values

variable (B)

/-- Stronger version of `CanClose`.
One gets an fppf-closed state whose parts on sufficiently many independent large columns,
and on any union thereof, are also fppf-closed. -/
def CanCloseColumns : Prop :=
  ∀ A : B.State, ∃ (p : B.Rows) (A' : B.State) (cols : ℕ → B.Rows),
    A.Places p A' ∧
    Pairwise (fun i j => Disjoint (Set.range (cols i)) (Set.range (cols j))) ∧
    FppfClosed A'.R ∧ ∀ (S) (j), Set.range (cols j) ⊆ S → FppfClosed (A'.part S)

/-- Boundary statement for matrix adjunction. -/
def ClosedTheorem : Prop := B.MatrixRoom → B.CanCloseColumns

variable {B}

theorem CanCloseColumns.canClose (h : B.CanCloseColumns) : B.CanClose := by
  intro A
  obtain ⟨p, A', _, h, _, hc, _⟩ := h A
  exact ⟨p, A', h, hc⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
