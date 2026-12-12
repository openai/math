module

public import OAI.NumberTheory.Transcendence.Exponential.Braid.Clean
public import OAI.NumberTheory.Transcendence.Arith.Often
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs

/-!
# Two-gate obstruction

Proof-independent interface between readout (adapted from P4 §§19–20)
and the obstruction argument (including a variant of P4 §§13–14 pricing).

Two arithmetic gate families on a large state, controlled by labels on two
rails, cannot have both properties (under the size/height hypotheses):

* The reference circuit can nearly produce a certain tensor, especially
  two shared labels (each among three sites). There is freedom to change
  the gates by low rank terms; the norms of all these parameters are unrestricted.
* At many embeddings both gates have a `CleanNear` approximation. The low rank
  terms again need not be small in norm.

The synthesized contradiction will combine a Euclidean tensor price gap with
a quantitative height transfer, via the common Tensor library. In contrast to
the plan mentioned in the Mask file, we can handle wraps with a digit split
rather than a separate catalyst.

Numerics use natural logs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Braid

open Arith MatrixApprox

/-- External labels (payloads `A`, `B`; idle `U`; rails `X`, `Y`) and
the two return legs (`R`, `V`) of the rails in our circuit.
A return value like `sendA a x` is set from the first rail `x` and
the value `a` of the A label at the A site. -/
structure Shape where
  A : Type
  B : Type
  U : Type
  X : Type
  Y : Type
  R : Type
  V : Type
  [finA : Fintype A]
  [finB : Fintype B]
  [finU : Fintype U]
  [finX : Fintype X]
  [finY : Fintype Y]
  [finR : Fintype R]
  [finV : Fintype V]
  [neA : Nonempty A]
  [neB : Nonempty B]
  [neU : Nonempty U]
  [neX : Nonempty X]
  [neY : Nonempty Y]
  [neR : Nonempty R]
  [neV : Nonempty V]
  sendA : A → X → R
  sendB : B → Y → V

namespace Shape

attribute [instance] finA finB finU finX finY finR finV
attribute [instance] neA neB neU neX neY neR neV

variable (P : Shape)

abbrev Msg := P.A × P.B × P.U

/-- Total payload. -/
def N : ℝ := logCard P.A + logCard P.B

structure Valid (s n : ℕ) : Prop where
  size : (s : ℝ)^30 ≤ P.N
  digits : Real.log P.N ≤ Real.log n / (s : ℝ)^30
  rails : logCard P.X + logCard P.Y ≤ 10 * P.N
  returnA : logCard P.R ≤ logCard P.X + (s : ℝ) ^ (-30 : ℤ)
  returnB : logCard P.V ≤ logCard P.Y + (s : ℝ) ^ (-30 : ℤ)

open scoped Classical in
/-- Reference success, with changes allowed up to absolute rank `r`.
The circuit entry is zero if either return value from the two intermediate
sites fails to match at the terminal site, which entails a zero target
entry, so we give the test only under these matching conditions. -/
def Reach (r h : ℝ) {S : Type} [Fintype S]
    (ga : P.X → Matrix S S ℂ) (gb : P.Y → Matrix S S ℂ) : Prop :=
  ∃ (A : P.X → Matrix S S ℂ) (B : P.Y → Matrix S S ℂ),
    (∀ x, LowRank r (A x - ga x)) ∧
    (∀ y, LowRank r (B y - gb y)) ∧
    ∃ (α : P.A → ℂ) (β : P.B → ℂ) (γ : P.Msg → P.X → P.Y → ℂ)
      (i : Matrix S P.Msg ℂ) (j : Matrix P.Msg S ℂ),
      ∀ (o o' : P.Msg) x x' y y' a b,
        P.sendA a x = P.sendA o'.1 x' →
        P.sendB b y = P.sendB o'.2.1 y' →
        ‖α a * β b * γ o' x' y' * (j * B y * A x * i) o' o -
          (if o = o' ∧ x = x' ∧ y = y' ∧ a = o.1 ∧ b = o.2.1 then 1 else 0)‖ ≤ Real.exp h

end Shape

open Filter

/-- Abstract two-gate obstruction. A contradiction under the joint
assumptions of cheap arithmetic, reference success, and clean embeddings. -/
def NoBraid : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ᶠ D : ℝ in atTop,
    ∀ (n : ℕ) [NeZero n] (P : Shape), P.Valid s n →
    ∀ (S : Type) [Fintype S] [Nonempty S], Nat.card S = Nat.card P.Msg →
      logCard S ≤ D ^ (0.0001 : ℝ) →
    ∀ (A : P.X → Matrix S S qbar) (B : P.Y → Matrix S S qbar),
      affineHeight (fun i : P.X × S × S => A i.1 i.2.1 i.2.2) ≤ (s : ℝ)^100 * D →
      affineHeight (fun i : P.Y × S × S => B i.1 i.2.1 i.2.2) ≤ (s : ℝ)^100 * D →
      P.Reach ((s : ℝ) ^ (-1000000 : ℤ) * Nat.card S) (-(D ^ (0.1 : ℝ)))
        (fun x => (A x).map (↑)) (fun y => (B y).map (↑)) →
      ¬ Often (1 / s) (fun σ =>
        let a x := (A x).map (fun z => (σ z : ℂ))
        let b y := (B y).map (fun z => (σ z : ℂ))
        (∀ x, MatSmall ((s : ℝ)^200 * D) (a x)) ∧
        (∀ y, MatSmall ((s : ℝ)^200 * D) (b y)) ∧
        CleanNear s n (logCard P.A) P.N
          ((s : ℝ) ^ (-2000000 : ℤ) * Nat.card S) (-((s : ℝ)^2000000 * D)) a b)

end OAI.NumberTheory.Transcendence.Exponential.Braid
