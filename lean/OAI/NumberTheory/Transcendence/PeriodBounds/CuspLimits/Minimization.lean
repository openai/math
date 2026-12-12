/-
This extends the cusp comparison argument for thermal activation in
*Arithmetic estimates* §F and *p-adic Schanuel* appendix.
-/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.PlaneOptima

/-!
# Minimizations
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena Filter
open scoped unitInterval NNReal Topology

namespace CuspComparison

section
variable [Digit]
variable {α : Type} (l : Filter α) (k : α → ℝ)
variable {A : α → Arena} (m : ∀ i, Meter (A i)) (t : Therm)
variable (B : α → DigitBand Duo)

/-- Squared displacement divided by r, the macroscopic cost to minimize. -/
def payment (x : ∀ i, A i (Labels (B i))) (i : α) :=
  dist (x i) ((B i).step (A i) t 0) ^ 2 / Real.log (k i)

structure Demand : Prop where
  single (x : ∀ i, A i (Labels (B i)))
    (low : ∀ᶠ i in l, Lower t.l (x i)) (τ : ℂ)
    (pass : Pass l k k m t.u x (fun _ => ask (pairQ τ))) :
    Floor l (t.width ^ 2) (payment k t B x)
  both (x : ∀ i, A i (Labels (B i)))
    (low : ∀ᶠ i in l, Lower t.l (x i))
    (plus : Pass l k k m t.u x (fun _ => ask plusQ))
    (minus : Pass l k k m t.u x (fun _ => ask minusQ)) :
    Floor l (2 * t.width ^ 2) (payment k t B x)
  distinguished (hw : 0 < t.width) (x y : ∀ i, A i (Labels (B i)))
    (low : ∀ᶠ i in l, Lower t.l (x i))
    (plus : Pass l k k m t.u x (fun _ => ask plusQ))
    (minus : Pass l k k m t.u y (fun _ => ask minusQ))
    (attains : Tendsto (payment k t B x) l (𝓝 (t.width ^ 2))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, c * √(Real.log (k i)) ≤ dist (x i) (y i)

/-- Attainment, strong-list quantifier. -/
def Delivered (x : ∀ i, A i (Labels (B i))) (q : Query Duo) (n : ℝ) :=
  (∀ i, Lower t.l (x i)) ∧
  Pass l k id m t.u x (fun _ => ask q) ∧
  Tendsto (payment k t B x) l (𝓝 n)

open StateSpace
variable [∀ i, (A i).Fold]

/-- Bands growing first at each fixed k. Arbitrary test indices, as long
as they tend to the iterated filter. -/
structure Minimum {β : Type} (f : Filter β) (p : β → α) (B : β → DigitBand Duo) : Prop where
  demand : Demand f (k ∘ p) (fun i => m (p i)) t B
  answers {v} (h : ControlledSeed l k m t plusQ v) :
    let a := fun i => complexMaxwell t (v (p i))
    Delivered f (k ∘ p) (fun i => m (p i)) t B
      (fun i => (a i).restrict (B i)) plusQ (t.width ^ 2) ∧
    Delivered f (k ∘ p) (fun i => m (p i)) t B
      (fun i => (a i).conj.restrict (B i)) minusQ (t.width ^ 2)
  both {v} (h : ControlledSeed l k m t reQ v) :
    let x := fun i => (glow t (v (p i))).toComplex.restrict (B i)
    Delivered f (k ∘ p) (fun i => m (p i)) t B x plusQ (2 * t.width ^ 2) ∧
    Delivered f (k ∘ p) (fun i => m (p i)) t B x minusQ (2 * t.width ^ 2)
end

/-- Payment required at test depth. Full optima on growing bands,
in particular full radial bands. -/
def PhaseMinimization : Prop :=
  ∀ [Digit] {α : Type} {l : Filter α} {k : α → ℝ} {A : α → Arena}
    [∀ i, (A i).FlagInterpolation] [∀ i, (A i).Fold] {m : ∀ i, Meter (A i)}
    (_ : AsymptoticMeasurements l k m) (t : Therm),
    (∀ (B : α → DigitBand Duo) (d : α → ℕ),
      Like l k (fun i => (Digit.val:ℝ)^d i) →
      (∀ᶠ i in l, ∀ j, Region.dark (d i) ≤ B i j) →
      Demand l k m t B) ∧
    Minimum l k m t (full l) Prod.fst (fun i => radial i.2) ∧
    ∀ {β : Type} (f : Filter β) (p : β → α) (B : β → DigitBand Duo),
      Tendsto (fun i => (p i,B i)) f (l.curry atTop) → Minimum l k m t f p B

end CuspComparison
end OAI.NumberTheory.Transcendence.PeriodBounds
