/-
This extends the cusp comparison argument for thermal activation in
*Arithmetic estimates* §F and *p-adic Schanuel* appendix.
-/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ClassicalBounds

/-!
# Meeting the lower bound by joint readings
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena Filter
open scoped unitInterval NNReal Topology

namespace CuspComparison
open ThetaGates OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped Classical

section
variable [Digit]
variable {ι κ : Type} [Fintype ι] [Fintype κ] {B : DigitBand ι}

def docket (n : κ × Labels B → Plane ℤ) (x : Labels B) :=
  (((B.cut 0).split x).2, fun j => n (j,x))

def afloat (A : Arena) (t : Therm) (C ε k : ℝ) (a : A (Labels B))
    (z : κ → Labels B → ℂ) : Prop :=
  ∃ (R : ℝ) (v : RoundTrip k R (fun jx : κ × Labels B => (√k : ℝ) * z jx.1 jx.2)),
    Quick v C ε ∧
    let b ζ := reread A t.l t.u (docket (v.knot ζ))
    Simple b ∧ a = ThetaGates.center b
end

/-- In F.8's setting: even for shorter bands, we meet the lower bound
by a family of boundary readings. -/
def Float : Prop :=
  ∀ [Digit] {α : Type} {U : Filter α} {k : α → ℝ}
    {A : α → Arena} [∀ i, (A i).FlagInterpolation] [∀ i, (A i).Fold] {m : ∀ i, Meter (A i)} {toll}
    (t : Therm)
    {κ : Type} [Fintype κ] {ι : α → Type} [∀ i, Fintype (ι i)]
    {B : ∀ i, DigitBand (ι i)}
    {lead : ∀ i, κ ↪ ι i} {d : α → ℕ} {D : ℝ}
    {z : ∀ i, κ → Labels (B i) → ℂ},
  Tendsto k U atTop →
  (∀ᶠ i in U, (m i).Laws (k i) toll) →
  0 ≤ D →
  Like U k (fun i => (Digit.val:ℝ) ^ d i) →
  let nice i := 1 ≤ k i ∧ Blocks (lead i) (d i) D (z i)
  (∀ᶠ i in U, nice i) →
  ∃ C, ∀ {ε : α → ℝ}, (∀ i, 0 < ε i) →
  ∃ a : ∀ i, A i (Labels (B i)),
    (∀ i, Lower t.l (a i) ∧ afloat (A i) t C (ε i) (max 1 (k i)) (a i)
      (if nice i then z i else 0)) ∧
    (∀ j, Pass U k id m t.u a (fun i => z i j)) ∧
    Tendsto (fun i => dist (a i) ((B i).step (A i) t 0)^2 / Real.log (k i))
      U (𝓝 ((Nat.card κ:ℝ) * t.width^2))

end CuspComparison
end OAI.NumberTheory.Transcendence.PeriodBounds
