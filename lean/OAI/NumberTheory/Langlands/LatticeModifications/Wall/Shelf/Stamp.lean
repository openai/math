module

import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Map.Good.CounterPass

/-!
# Stamps on a system of eligible paid measurements

Stamp is a rule for evaluating each eligible Script (one piecewise-polynomial
operation) on each available Counter (paid geometry). We use partial Stamp,
correct and controlled only on available and eligible entries. Results with
bounds refer always to that domain.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open Lab

universe u
variable {R : Roster}

/-- A shelf of paid geometry. The indexing can include data about how
each Counter is realized. Only healthy counters with `ok` are used. -/
structure Shelf (S : Shape R) (σ : Type) where
  X : Type u
  q : X → Counter S σ
  ok : X → Prop
  move {x y} : (q x).Map (q y) → Prop

namespace Shelf
variable {S : Shape R} {σ : Type} [Finite σ] (A : Shelf S σ)

structure Active (x : A.X) : Prop where
  ok : A.ok x
  healthy : (A.q x).Healthy

abbrev Script (x : A.X) := (A.q x).desk.Script

/-- The domain on which we stamp. -/
def Domain (x : A.X) (s : A.Script x) :=
  A.Active x ∧ (A.q x).dir.Eligible s

/-- A value for every potential measurement (totalized). -/
abbrev Stamp := (x : A.X) → A.Script x → ℂ

variable {A}
namespace Stamp

variable (μ : A.Stamp)

/-- Compatibility with symbolic identities and refinement, on eligible scripts. -/
structure Valid : Prop where
  blend {x} (a : A.Active x) {s t w z}
    (hs : (A.q x).dir.Eligible s)
    (ht : (A.q x).dir.Eligible t)
    (hw : (A.q x).dir.Eligible w)
    (h : (A.q x).desk.Blend s t z w) : μ x s = μ x t + z * μ x w
  rise {x y} (a : A.Active x) (b : A.Active y) {f : (A.q x).Map (A.q y)}
    (r : A.move f) (g : f.Good) {s} (hs : (A.q x).dir.Eligible s) :
    μ y ((g.deskHom b.healthy).script s) = μ x s

/-- Wall: respects identities modulo vertical terms. -/
structure Calm : Prop where
  cong {x} (a : A.Active x) {s t}
    (hs : (A.q x).dir.Eligible s)
    (ht : (A.q x).dir.Eligible t)
    (h : (A.q x).desk.Cong s t) : μ x s = μ x t

/-- Uniform control at a chosen nonnegative width. -/
structure Affords (T : Tariff) (y : σ → ℝ) (m : ℝ) : Prop where
  nn : 0 ≤ y
  nonneg : 0 ≤ m
  bound {x} (a : A.Active x) {s t r}
    (hs : (A.q x).dir.Cheap s t r ((A.q x).dir.old.vec y)) :
    ‖μ x s‖ ≤ T.bill t r * m

structure Licensed : Prop extends μ.Valid where
  affords : ∃ T y m, (orthant σ).Pos y ∧ μ.Affords T y m


variable {μ}

lemma Valid.agree (v : μ.Valid) {x} (a : A.Active x) {s t}
    (hs : (A.q x).dir.Eligible s)
    (ht : (A.q x).dir.Eligible t)
    (h : (A.q x).desk.Agree s t) : μ x s = μ x t := by
  simpa using v.blend a hs ht ht (h.blend t)

/-- Agrees up to a scalar on all entries related by a comparison of two
shelves. -/
def Compare {R' : Roster} {U : Shape R'} {τ : Type} [Finite τ] {B : Shelf U τ}
    (μ : A.Stamp) (rel : ∀ x y, (A.q x).Map (B.q y) → Prop) (c : ℂ) (ν : B.Stamp) :=
  ∀ ⦃x y⦄, A.Active x → ∀ (b : B.Active y) ⦃f⦄, rel x y f →
  ∀ (g : f.Good) ⦃s⦄, (A.q x).dir.Eligible s →
    ν y ((g.deskHom b.healthy).script s) = c * μ x s

end Stamp
end Shelf
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

