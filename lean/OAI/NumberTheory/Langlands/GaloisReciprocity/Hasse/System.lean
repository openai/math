module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ComponentTrace
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HodgeTrace
public import OAI.NumberTheory.Langlands.FRep.CyclicTrace
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Basic.Complex.Basic

/-!
# Hasse–Weil inputs

Formal sums of smooth proper varieties with finite-group coefficient
projectors (in particular torsor presentations giving local systems of
finite monodromy). We do not require a quotient variety: we are defining
V_m by the averaging formula, the RHS in the manuscript's `eq:hasse-V`.
Also we do not require pure dimension or restrict the cohomological degree.

Use algebraic Hodge number and étale real-trace encoding for the
archimedean factor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

open CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory

variable (F E : Type) [Field F] [Field E]

/-- Coefficient datum: right G action and G-representation over E.
A finite étale torsor over a smooth proper variety supplies such data. -/
structure Piece where
  Y : Var F
  G : Type
  [group : Group G]
  [finite : Fintype G]
  right : G → End Y.obj
  right_one : right 1 = 𝟙 _
  right_mul : ∀ g h, right (g * h) = right g ≫ right h
  U : FRep E G

attribute [instance] Piece.group Piece.finite

/-- Finite family, to also allow variable coefficient rank
on different connected components. -/
structure System where
  ι : Type
  [finite : Fintype ι]
  obj : ι → Piece F E

attribute [instance] System.finite

variable {F E}

namespace Piece

variable (P : Piece F E)

def single : System F E := ⟨Unit, fun _ => P⟩

def dual : Piece F E := { P with U := P.U.dual }

/-- Character is self-dual on each component stabilizer. For a
torsor presentation, this expresses self-duality of the system:
a G-equivariant locally constant family of dualities is exactly,
orbit by orbit of components, a duality for the stabilizer. -/
def SelfDual : Prop :=
  ∀ g, P.Y.FixesComponent (P.right g) → P.U.char g = P.U.dual.char g

theorem right_finite (g) : IsOfFinOrder (P.right g) := by
  have : ∀ n : ℕ, P.right (g^n) = P.right g ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, P.right_one]; rfl
    | succ n ih => rw [pow_succ, P.right_mul, ih, pow_succ']; rfl
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, orderOf_pos g, by rw [← this, pow_orderOf_eq_one, P.right_one]; rfl⟩

variable [NumberField F]

/-- Hodge number in bidegree (a, m-a) via algebraic de Rham
graded traces, with coefficient projector. -/
def hodge [HodgeTrace] (σ : E →+* ℂ) (η : F →+* ℂ) (m : ℕ) (a : ℤ) : ℂ :=
  (Fintype.card P.G : ℂ)⁻¹ * ∑ g, η (grTrace P.Y m a (P.right g)) * σ (P.U.char g)

variable [Cohomology] [FiniteDimensionality]
  {l : ℕ} [Fact l.Prime] (j : E →+* QpBar l) (m : ℕ)

def tens : FRep (QpBar l) (AbsGal F) :=
  (P.Y.rep l m).tensor (.trivial _ _ (P.U.map j))

def diagonal (g : P.G) : (P.tens j m).Hom (P.tens j m) :=
  FRep.tensorEnd _ (Var.repMap l m (P.right g)) ((P.U.map j).ρ g)

/-- Invariants under diagonal action, `eq:hasse-V`. -/
def V : FRep (QpBar l) (AbsGal F) := (P.tens j m).averageRange (P.diagonal j m)

end Piece

namespace System

variable (L : System F E)

def dual : System F E := ⟨L.ι, fun i => (L.obj i).dual⟩

def SelfDual : Prop := ∀ i, (L.obj i).SelfDual

variable [NumberField F]

def hodge [HodgeTrace] (σ : E →+* ℂ) (η : F →+* ℂ) (m : ℕ) (a : ℤ) : ℂ :=
  ∑ i, (L.obj i).hodge σ η m a

variable [Cohomology] [FiniteDimensionality]
  {l : ℕ} [Fact l.Prime]

def V (j : E →+* QpBar l) (m : ℕ) : FRep (QpBar l) (AbsGal F) :=
  .pi fun i => (L.obj i).V j m

/-- V_m with λ = ι⁻¹σ. -/
def rep (σ : E →+* ℂ) (m : ℕ) (ι : QpBar l ≃+* ℂ) : FRep (QpBar l) (AbsGal F) :=
  L.V (ι.symm.toRingHom.comp σ) m

end System
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
