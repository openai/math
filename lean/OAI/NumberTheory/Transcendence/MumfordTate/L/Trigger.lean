module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Slot
public import OAI.NumberTheory.Transcendence.Compiler.Slots.Spec

/-!
# Archimedean interface for B

Across a grid of de Rham parameters, stack script outputs along
the state channel. Repeat in dedicated copies. We have

* a success criterion: resolving samples for each idle index, using
  disjoint grid/sheet pairs;
* a defeat criterion: low coverage cost up to small drift of samples,
  with the approximating samples still invariant under monodromy.

The two criteria have a common game for a specified idle size and
jet length, while the implementations can vary, in particular the
grid itself. Success (`good`) uses raw coordinates, defeat (`terminal`)
uses physical coordinates. We work with unrounded stations.

All logs natural.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L.Trigger

open Compiler Filter Tensor.Sensor
open Fintype (card)

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  {C : Core T F}

def fee (T F : Type) [Fintype T] [Fintype F] (cost : ℝ) (k m idle : ℕ) : ℝ :=
  ((idle:ℝ) * m) * (k:ℝ) ^ (2 * (card T + card F)) / cost

/-- Disjoint resolving samples. -/
def Rich {S : Type} (k m idle : ℕ) (W : S → T → ℂ) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (f : I × J → S),
    idle ≤ card I ∧ Function.Injective f ∧
    ∀ i, Samples.Resolves (k-1) m (fun j => W (f (i,j)))

structure Test (A : ℕ) (cost : ℝ) (copies : ℕ) (sc : Script T F) (t : Tape qbar)
    (K : ℝ) (k m idle : ℕ) (g : Game (cost * m) cost)
    {n : ℕ} [NeZero n] {Sh : Type} [Fintype Sh] [DecidableEq Sh]
    (X : Charts C n Sh)
    {I : Type} [Fintype I] [DecidableEq I]
    (d : I → Sh → T → ℚ) (z : I → T → ℂ) : Prop where
  good (h : Rich k m idle (fun x : I × Sh => samplePt C.P (d x.1 x.2) (z x.1))) :
    ∃ a : Fin copies → ℕ → ℂ, ¬ g.lost 0 (fee T F cost k m idle)
      (stack fun i : Fin copies × I => X.raw 0 (z i.2) sc (a i.1) k t.here m)
  terminal (σ : qbar →+* ℂ) (a : Fin copies → ℕ → ℂ) (ha : ∀ b j, ‖a b j‖ ≤ 1)
      {W' : I × Sh → T → ℂ}
      (fixed : ∀ i p s, W' (i,X.move p s) = W' (i,s))
      (close : ∀ i s, ‖samplePt C.P (d i s) (z i) - W' (i,s)‖ ≤ Real.exp (-(m:ℝ)/A))
      (thin : Samples.Thin A k W') :
    Slots.Falters g 1 (4 * fee T F cost k m idle) (K*m)
      (stack fun i : Fin copies × I => X.physical 0 (z i.2) sc (a i.1) k (t.map σ) m)

def Tests (C : Core T F) (A : ℕ) (cost : ℝ) (copies : ℕ) (sc : Script T F) (t : Tape qbar)
    (K : ℝ) (k D : ℕ) (N : ℝ) (m idle : ℕ) (g : Game (cost * m) cost) : Prop :=
  ∀ {n : ℕ} [NeZero n] {Sh : Type} [Fintype Sh] [DecidableEq Sh],
    (card Sh:ℝ) ≤ Real.exp ((A:ℝ)*m) →
    ∀ (X : Charts C n Sh), X.Valid → X.Tame D →
      ∀ {I : Type} [Fintype I] [DecidableEq I],
        card I * card Sh ≤ A * idle * k ^ card T →
        ∀ (d : I → Sh → T → ℚ) (z : I → T → ℂ),
          (∀ i, Slot.Lifts A 0 X (d i)) →
          (∀ i, ‖z i‖ ≤ Real.exp (m/N)) →
          Test A cost copies sc t K k m idle g X d z

structure Produces (C : Core T F) (A : ℕ) (cost H : ℝ) (copies : ℕ)
    (sc : Script T F) (t : Tape qbar) : Prop where
  cost_ge : 1 ≤ cost
  cost_le : cost ≤ H
  copies_pos : 0 < copies
  special : t.Special C.a H
  game (K : ℝ) : 1 ≤ K →
    ∀ᶠ k in atTop, ∀ D, ∀ᶠ N in atTop, ∀ᶠ (m : ℕ) in atTop,
      ∀ (idle : ℕ), 0 < idle → (idle:ℝ) ≤ Real.exp ((A:ℝ)*m) →
        ∃ g, Tests C A cost copies sc t K k D N m idle g

/-- Uniform statement for the B argument. -/
class Claim : Prop where
  script {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F] [Nonempty T]
      (C : Core T F) :
    ∃ sc, ∀ A : ℕ, 2 ≤ A →
      ∃ cost H copies t, Produces C A cost H copies sc t

end OAI.NumberTheory.Transcendence.MumfordTate.L.Trigger
