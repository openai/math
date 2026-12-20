module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.RationalCycle
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Projectivization

/-!
# Numerical equivalence

Cycle operations and numerical triviality by Segre number tests. We
state a theorem `Numbers` identifying numerical triviality with triviality
of the trace pairing of the cycle class against all algebraic classes,
in any strong theory.

We also include a generation theorem in the statement. On each
connected component, every algebraic class is obtained from the unit
by applying some test operator (polynomial in Segre operations); each
test acts by cup product with the class obtained by applying it to the
unit. This characterizes the product modulo homological equivalence,
or modulo numerical: realize one factor as a Segre polynomial modulo
the equivalence and apply the same operator to the other factor.

Thus we can work directly with rational cycles modulo these equivalences.
In particular for numerical motives we need no Chow ring. Convention on
numerical cycles is the test definition (as in Fulton's intersection
theory), not an appeal to a comparison theorem with other definitions
importing Chow groups. We test degrees after all Segre operations and
their composites, including the empty composite. Equivalently one can
test with Chern polynomials; the Segre and Chern operations differ by
inverse-triangular reparametrization. We take projectivization parametrizing
quotients, so our Segre tests correspond to the lines-convention Segre
classes for dual bundles. Always use componentwise definitions
(important when testing 0-cycles). We allow tester choices already on
cycles; the criterion will not depend on them.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

universe u v w

open SFT

variable {k E : Type} [Field k] [Field E]
variable {X Y Z : SchFT k} {d : ℕ}
variable {H : Coh.{u} k E} {c : H.C1} {t : H.Trace}

namespace RationalCycle

open Classical in
/-- Degree of the 0-dimensional part (over an algebraically closed field). -/
def degree (X : SchFT k) : RationalCycle X →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun x => if IsClosed ({x} : Set X.X) then 1 else 0

def fundamental (X : SchFT k) (r : ℕ) (I : X.X.IdealSheafData) : RationalCycle X :=
  ofCycles X r (X.fundamental r I)

def unit (X : SchFT k) : RationalCycle X :=
  fundamental X 0 ⊥

/-- Proper push. -/
def push (f : X ⟶ Y) : RationalCycle X →ₗ[ℚ] RationalCycle Y :=
  Finsupp.linearCombination ℚ fun x => f.hom.residueDegree x • prime Y (f.hom x)

/-- Flat pull (codimension-`r` part on codimension-`r` cycles). -/
def pull (f : X ⟶ Y) : RationalCycle Y →ₗ[ℚ] RationalCycle X :=
  Finsupp.linearCombination ℚ fun y =>
    fundamental X (cod Y y) ((pointIdeal y).comap f.hom)

/-- Effective Cartier divisor cut on the prime, by a line bundle section. -/
def Divisor (L : X.X.Line) (x : X.X) (z : RationalCycle X) : Prop :=
  ∃ (s : X.X.Raw), L.Reg s ∧ IsUnit (s x) ∧
    ∃ (I : X.X.IdealSheafData),
      (∀ y, I.stalk y = (pointIdeal x).stalk y ⊔ Ideal.span {s y}) ∧
      z = fundamental X (cod X x + 1) I

abbrev Op (X : SchFT k) := Module.End ℚ (RationalCycle X)

/-- Operations of cutting by a line bundle (by differences of divisors). -/
def IsCut (L : X.X.Line) (u : Op X) : Prop :=
  ∀ x : X.X, ∃ (M N : X.X.Line) (a b : RationalCycle X),
    (M * L).Isomorphic N ∧ Divisor M x a ∧ Divisor N x b ∧
    u (prime X x) = b - a

/-- Data needed to perform Segre operations for a bundle: a projective
bundle with its tautological O(1), and cuts with the latter. -/
structure Data (V : SheafM X.X) (n : ℕ) where
  space : SchFT k
  π : space ⟶ X
  L : space.X.Line
  pb : SmoothProjectiveBundle V (n+1) π.hom L
  cut : Op space
  isCut : IsCut L cut

/-- The Segre operation on cycles. -/
def segre {V : SheafM X.X} {n : ℕ} (D : Data V n) (i : ℕ) : Op X :=
  push D.π ∘ₗ (D.cut ^ (n+i)) ∘ₗ pull D.π

/-- Any choices for every vector bundle of constant positive rank. -/
abbrev Tests (X : SchFT k) :=
  ∀ (V : SheafM X.X) (n : ℕ), V.VBOfRank (n+1) → Data V n

/-- Test operators are polynomials in positive Segre operations. -/
def testers (τ : Tests X) : Subalgebra ℚ (Op X) :=
  Algebra.adjoin ℚ {u | ∃ V n h i, u = segre (τ V n h) (i+1)}

def TrivialFor (τ : Tests X) (z : RationalCycle X) : Prop :=
  ∀ u ∈ testers τ, degree X (u z) = 0

/-- Numerical triviality by Segre number tests, applied componentwise. -/
def NumericallyTrivial (z : RationalCycle X) : Prop :=
  ∀ (Y : SchFT k), SP Y → ConnectedSpace Y.X →
    ∀ (f : Y ⟶ X), IsOpenImmersion f.hom →
      ∀ τ : Tests Y, TrivialFor τ (pull f z)

end RationalCycle

namespace Coh

open RationalCycle

variable [CharZero E] (H)

def Radical (c : H.C1) (t : H.Trace) (x : H.Total X) : Prop :=
  ∀ y ∈ H.alg (H.cycle c) X, t X (x*y) = 0

structure Numbers (c : H.C1) (t : H.Trace) : Prop where
  cuts {X : SchFT k} (hx : SP X) (L : X.X.Line) : ∃ u, IsCut L u
  tests {X : SchFT k} (hx : SP X) : Nonempty (Tests X)

  push {X Y : SchFT k} (hx : SP X) (hy : SP Y) (f : X ⟶ Y) (z : RationalCycle X) :
    H.qcl c Y (RationalCycle.push f z) = H.push t f (H.qcl c X z)
  pull {X Y : SchFT k} (hx : SP X) (hy : SP Y) (f : X ⟶ Y) (flat : Flat f.hom) (z : RationalCycle Y) :
    H.qcl c X (RationalCycle.pull f z) = H.pullTotal f (H.qcl c Y z)
  unit {X : SchFT k} (hx : SP X) : H.qcl c X (RationalCycle.unit X) = 1
  trace {X : SchFT k} (hx : SP X) (z : RationalCycle X) : t X (H.qcl c X z) = degree X z
  divisor {X : SchFT k} (hx : SP X) {L : X.X.Line} {x} {z : RationalCycle X} (h : Divisor L x z) :
    H.qcl c X z = H.cTotal c X L * H.prime c X x
  cut {X : SchFT k} (hx : SP X) {L : X.X.Line} {u} (h : IsCut L u) (z : RationalCycle X) :
    H.qcl c X (u z) = H.cTotal c X L * H.qcl c X z

  test {X : SchFT k} (hx : SP X) {τ : Tests X} {u} (h : u ∈ testers τ) (z : RationalCycle X) :
    H.qcl c X (u z) = H.qcl c X (u (RationalCycle.unit X)) * H.qcl c X z

  generates {X : SchFT k} (hx : SP X) (conn : ConnectedSpace X.X)
      (τ : Tests X) {x} (alg : x ∈ H.alg (H.cycle c) X) :
    ∃ u ∈ testers τ, H.qcl c X (u (RationalCycle.unit X)) = x

  iff {X : SchFT k} (hx : SP X) (z : RationalCycle X) :
    NumericallyTrivial z ↔ H.Radical c t (H.qcl c X z)
  iff_connected {X : SchFT k} (hx : SP X) (conn : ConnectedSpace X.X)
      (τ : Tests X) (z : RationalCycle X) :
    NumericallyTrivial z ↔ TrivialFor τ z
  iff_partition {X : SchFT k} (hx : SP X)
      {ι : Type} [Fintype ι] {U : ι → SchFT k}
      (f : ∀ i, U i ⟶ X) (hf : Partition (fun i => (f i).hom))
      (z : RationalCycle X) :
    NumericallyTrivial z ↔ ∀ i, NumericallyTrivial (RationalCycle.pull (f i) z)

end Coh

class NumericalCriterion : Prop where
  numbers {k E : Type} [Field k] [IsAlgClosed k] [Field E] [CharZero E]
    {H : Coh.{u} k E} {c : H.C1} {t : H.Trace} (h : H.Strong c t) :
    H.Numbers c t

lemma Coh.Strong.numbers [NumericalCriterion.{u}] [IsAlgClosed k] [CharZero E] (h : H.Strong c t) :
    H.Numbers c t :=
  NumericalCriterion.numbers h

namespace Coh

lemma commute_alg {cl : H.Cl} {x : H.Total X} (hx : x ∈ H.alg cl X) (y : H.Total X) :
    x * y = y * x := by
  refine algInduction x hx (fun _ _ _ => H.incl_commute X (even_two_mul _) _ _) ?_
  intro _ _ _ _ h g
  rw [add_mul, h, g, mul_add]

def radical (H : Coh.{u} k E) (c : H.C1) (t : H.Trace) (X : SchFT k) :
    Submodule E (H.Total X) where
  carrier := {x | H.Radical c t x}
  zero_mem' _ _ := by simp
  add_mem' h g y hy := by rw [add_mul, map_add, h _ hy, g _ hy, add_zero]
  smul_mem' _ _ h y hy := by rw [smul_mul_assoc, map_smul, h _ hy, smul_zero]

variable (s : H.Strong c t)
include s

lemma Radical.mul (hx : SP X) {x y} (h : H.Radical c t x)
    (g : y ∈ H.alg (H.cycle c) X) : H.Radical c t (x*y) :=
  fun _ he => by rw [mul_assoc]; exact h _ (s.alg_mul hx g he)

lemma Radical.push (hx : SP X) (hy : SP Y) (f : X ⟶ Y) {x} (h : H.Radical c t x) :
    H.Radical c t (H.push t f x) :=
  fun _ he => by rw [s.trace_push_mul hy]; exact h _ (s.alg_pull hx hy f he)

lemma Radical.pull (hx : SP X) (hy : SP Y) (f : X ⟶ Y) {y} (h : H.Radical c t y) :
    H.Radical c t (H.pullTotal f y) := by
  intro x he; have he' := s.alg_push hx hy f he
  rw [← commute_alg he, ← s.trace_push_mul hy, commute_alg he']; exact h _ he'

end Coh

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
