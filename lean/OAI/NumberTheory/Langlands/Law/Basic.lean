module

public import OAI.NumberTheory.Langlands.ActionA.ModuleAction
public import OAI.NumberTheory.Langlands.TensorMeasured
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# External law tests

See Paper 4, Definitions neutral:law and law:compatible.
Shape categories and coefficients are small additive categories, typically
with coefficient category also a `TensorMeasured` category.

An external law measures ranks of **paired arrows**
`∑ F(f i) ⊗ j(g i)`, where `F` interprets the shape and `j` interprets
the coefficients, typically in a step on the coefficient category.
In operations on laws, the shape and coefficient slots need not bear the
same kinds of structure.

* `Fmt C ι`: ι-indexed *parallel* arrow format.
* `Test C A`: test, pairing two formats of the same arity.
* `TLaw C A`: real measurements on tests.
* `observe F j`: external law.
* `L.rk f`, `L.mass x`: rank and length deduced from an external law.
* `IsBalanced S L`: compatibility equation for coefficients, reducing
  the external law to ranks on internal arrows.

Rectangular matrices are not needed in tests since both shape categories have
finite biproducts. Lengths of arbitrary PP tests are determined by ranks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands

open scoped Ac

/-- Tuple of parallel arrows. -/
structure Fmt (C : Ac.{0}) (ι : Type) where
  src : C
  tgt : C
  arr : ι → Mor src tgt

variable {A B C D E : Ac.{0}} {ι κ : Type}

namespace Fmt

def reindex (p : Fmt C ι) (e : κ → ι) : Fmt C κ := ⟨p.src, p.tgt, fun i => p.arr (e i)⟩

def map (p : Fmt C ι) (F : AF C D) : Fmt D ι :=
  ⟨F p.src, F p.tgt, fun i => F.map (p.arr i)⟩

def one {X Y : C} (f : Mor X Y) : Fmt C (Fin 1) := ⟨X, Y, fun _ => f⟩

def pair [Fintype ι] (H : BiAF C A B) (p : Fmt C ι) (q : Fmt A ι) :
    Mor (H p.src q.src) (H p.tgt q.tgt) :=
  ∑ i, H.map (p.arr i) (q.arr i)

end Fmt

/-- Test shape. The first format belongs to the diagram ('shape'), the second
to the coefficient category. -/
structure Test (C A : Ac.{0}) where
  n : ℕ
  left : Fmt C (Fin n)
  right : Fmt A (Fin n)

namespace Test

def pair (t : Test C A) (H : BiAF C A B) :
    Mor (H t.left.src t.right.src) (H t.left.tgt t.right.tgt) :=
  Fmt.pair H t.left t.right

def map (t : Test C A) (F : AF C D) (G : AF A B) : Test D B :=
  ⟨_, t.left.map F, t.right.map G⟩

def swap (t : Test C A) : Test A C := ⟨_, t.right, t.left⟩

def one {X Y : C} {a b : A} (f : Mor X Y) (g : Mor a b) : Test C A :=
  ⟨1, Fmt.one f, Fmt.one g⟩

end Test

/-- Measurements on tests. -/
abbrev TLaw (C A : Ac.{0}) := Test C A → ℝ

namespace TLaw

def pullBoth (L : TLaw C A) (F : AF D C) (j : AF B A) : TLaw D B :=
  fun t => L (t.map F j)

def pull (L : TLaw C A) (F : AF D C) : TLaw D A := L.pullBoth F (AF.id A)

def pullCoeff (L : TLaw C A) (j : AF B A) : TLaw C B := L.pullBoth (AF.id C) j

@[simp]
theorem pull_id (L : TLaw C A) : L.pull (AF.id C) = L := rfl

theorem pull_pull (L : TLaw C A) (F : AF D C) (G : AF E D) :
    (L.pull F).pull G = L.pull (G.seq F) := rfl

variable [Tensor A] (L : TLaw C A)

/-- Underlying arrow measurements. -/
def rk {X Y : C} (f : Mor X Y) : ℝ := L (.one f (aid (tUnit A)))

def mass (X : C) : ℝ := L.rk (aid X)

@[simp]
theorem pull_rk (F : AF D C) {X Y : D} (f : Mor X Y) :
    (L.pull F).rk f = L.rk (F.map f) := rfl

@[simp]
theorem pull_mass (F : AF D C) (X : D) :
    (L.pull F).mass X = L.mass (F X) := by
  rw [mass, pull_rk, AF.map_aid]; rfl

end TLaw

section

variable [Abel B] [Measured B]

def observeBi (H : BiAF C A B) : TLaw C A :=
  fun t => (len B).rk (t.pair H)

variable [Tensor B]

/-- Law observed on a diagram in B, with coefficient functor j. -/
def observe (F : AF C B) (j : AF A B) : TLaw C A :=
  observeBi ((tensorBi B).pre F j)

/-- Law observed with endogenous coefficients. -/
def own (F : AF C B) : TLaw C B := observe F (AF.id B)

theorem observe_pull (F : AF C B) (j : AF A B) (G : AF D C) :
    (observe F j).pull G = observe (G.seq F) j := rfl

theorem observe_pullCoeff (F : AF C B) (j : AF A B) (i : AF D A) :
    (observe F j).pullCoeff i = observe F (i.seq j) := rfl

end

section

variable [Tensor A]

/-- Reconstitute a law from arrow measurements via an action. -/
def internal (S : ActionA C A) (r : ∀ {X Y : C}, Mor X Y → ℝ) : TLaw C A :=
  fun t => r (t.pair S)

/-- External-law compatibility equation: testing with coefficients in the target
or in the source gives the same result. By associativity and the unit, this
single equation also controls versions with *both* kinds present at once. -/
def IsBalanced (S : ActionA C A) (L : TLaw C A) : Prop :=
  ∀ t : Test C A, L t = L.rk (t.pair S)

theorem isBalanced_iff (S : ActionA C A) (L : TLaw C A) :
    IsBalanced S L ↔ L = internal S L.rk := funext_iff.symm

end

end OAI.NumberTheory.Langlands.Law

