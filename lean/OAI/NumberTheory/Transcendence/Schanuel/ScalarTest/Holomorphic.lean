module

public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Column
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Disc
import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Boundary

/-!
# A varying arrow from the seed propagates holomorphically
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter DigitPhase
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι}

namespace ScalarTest

variable {X : ι → Type} [∀ i, Alphabet (X i)]

open Metric

variable (W : ScalarTest M) [MatrixAction.LocalBound]

private theorem rim_wave [StateSpace.Facts] [∀ i, AddCommGroup (X i)]
    {a : (ι → ClosedUnitDisc) → LimitState M.toScaledFamily X} (ha : Disc a)
    {f : ∀ i, ℂ → X i → ℂ}
    (hc : ∀ i y, ContinuousOn (fun z => f i z y) (closedBall 0 1))
    (hd : ∀ i y, DifferentiableOn ℂ (fun z => f i z y) (ball 0 1))
    {P : (ι → ClosedUnitDisc) → Prop}
    (h : ∀ z {x : StateFamily M.toScaledFamily X}, x.Caps 0 1 → x.Represents (a z) →
      (P z ↔ W.Wave x (fun i => f i (z i))))
    (hr : ∀ ζ, P (rim ζ)) (z) : P z := by
  obtain ⟨p,hp,hcap,hs⟩ := ha
  let x (z : ι → ClosedUnitDisc) : StateFamily M.toScaledFamily X := fun i => p i (z i)
  have hh (z) : P z ↔ W.Wave (x z) (fun i => f i (z i)) :=
    h z (.of_forall fun i => hcap i _ (z i).property) (hs z)
  choose ζ hζ using fun i => (W.actionFamily i).pay_rim (hp i) (fun t _ =>
    MatrixAction.LocalBound.soft _ (by norm_num) (by norm_num) (StateSpace.Lower.switchable
      (hcap i _ (sphere_subset_closedBall t.property)).lower))
    (hc i) (hd i) (z i).property
  exact (hh z).mpr (wave (((hh _).mp (hr ζ)).negligible.add (negligible_const M 1)) (.of_forall hζ))

variable [StateSpace.Facts] [DecodingBounds] {α : Type} [Fintype α]
open Register MovingFlags

/-- Arrow propagation for a bounded holomorphic column.
Explicit quasi proviso here to separate expenses from the digit arithmetic. -/
theorem bandTest_iridescent
    {g : ι → ℂ → Matrix α Unit ℂ}
    (hd : ∀ i j, DiffContOnCl ℂ (fun z => g i z j ()) (ball 0 1))
    {B : ℝ} (hb : ∀ z : ι → ClosedUnitDisc, ∀ᶠ i in M.U, ∀ j, ‖g i (z i) j ()‖ ≤ B)
    {a : (ι → ClosedUnitDisc) → Register M.toScaledFamily M.N α} (ha : Disc a) :
    let G (z : ι → ClosedUnitDisc) := matrixGerm M.U (fun i => g i (z i))
    let P z := Arrow (G z) (W.bandTest true M.N) (a z)
    (∀ z, M.QuasiAdditive (q M.N (G z))) → (∀ ζ, P (rim ζ)) → ∀ z, P z := by
  intro G P hq
  refine W.rim_wave ha (f := fun i z y => ∑ j, g i z j () * color true (y j)) ?_ ?_ ?_
  · intro i y
    exact continuousOn_finsetSum _ fun j _ => ((hd i j).continuousOn_ball).mul_const _
  · intro i y
    exact DifferentiableOn.fun_sum fun j _ => ((hd i j).differentiableOn).mul_const _
  · intro z _ hc hx
    exact W.arrow_bandTest true hc hx (hb z) (hq z)

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
