module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Drift

/-!
# Local bounds for holomorphic matrix families

The assembly interface here covers the part of MH §F2–3 after
`MatrixAction.thermal`: tiny joint transvection on two ghosts (possibly
at different temperatures) ⇒ inexpensive bills for elementary gates
with tiny controlled entries ⇒ continuity and tiny-parameter bounds
for block holomorphic families close to the identity.

`diskBound` is just a constant; not optimized here. It does **not**
depend on the thermal scale k, number of blocks, label dimension, etc.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MatrixAction

open Circuit ComplexGL Metric

def diskBound (C : ℝ) : ℝ := 256 * C / (1 - Real.exp (-1 / (2 * C)))

theorem diskBound_pos {C : ℝ} (hC : 0 < C) : 0 < diskBound C :=
  div_pos (by positivity) <| sub_pos.mpr <| Real.exp_lt_one_iff.mpr <|
    div_neg_of_neg_of_pos (by norm_num) (by positivity)

class LocalBound : Prop where
  /-- The regularity test automatically succeeds on switchable states.
  In particular, we can then use `diskCenter` and `fee_holo`. -/
  soft {A : StateSpace} {k C : ℝ} (T : MatrixAction A k C) {X : Type} [Alphabet X]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      {l u : ℝ} (hl : |l| ≤ 2) (hu : |u| ≤ 2)
      {x : A X} (hx : Switchable x l id) :
    Soft (Q := Q) (T.bill x u)
  /-- Cheap queries for a holomorphic SL(2) family in each block,
  all evaluated at a common label-dependent parameter. -/
  tiny_reel {A : StateSpace} {k C : ℝ} (T : MatrixAction A k C) {X : Type} [Alphabet X]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      {l u : ℝ} (hl : |l| ≤ 2) (hu : |u| ≤ 2)
      {x : A X} (hx : Switchable x l id)
      {g : ℂ → Q → ComplexGL (Fin 2)} (hg : HolomorphicDisk g)
      (hsmall : ∀ z ∈ closedBall (0:ℂ) 1, ∀ q i j, ‖((g z q).val - 1) i j‖ ≤ 1/10)
      {δ : X → ℂ} (hδ : ∀ a, ‖δ a‖ ≤ Real.exp (-k)) :
    T.bill x u (fun a => block (g (δ a))) ≤ diskBound C
  /-- Special case for phase queries. -/
  tiny_fee {A : StateSpace} {k C : ℝ} (T : MatrixAction A k C) {X : Type} [Alphabet X]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      {l u : ℝ} (hl : |l| ≤ 2) (hu : |u| ≤ 2)
      {x : A X} (hx : Switchable x l id)
      {w : Q → ℂ} (hw : ∀ q, ‖w q‖ ≤ 1)
      {z : X → ℂ} (hz : ∀ a, ‖z a‖ ≤ Real.exp (-4 * k)) :
    T.fee x u w z ≤ diskBound C

end OAI.NumberTheory.Transcendence.Schanuel.MatrixAction
