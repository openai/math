module

public import OAI.NumberTheory.Langlands.Tensor.GaugeAPI
import OAI.NumberTheory.Langlands.Tensor.Contract
import OAI.NumberTheory.Langlands.Tensor.Move
import OAI.NumberTheory.Langlands.Tensor.Upgrade

/-!
# Relating local tensor functional rules to Law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.ScoreResults

variable {X K : Type} [Field K]

/-- Basic rules as in P1 local functional definition (only ask for
binary direct sums of like format). -/
structure LocalInput (p : Price X K) (τ : Tariff K) (w : Finset X → ℝ) : Prop
    extends p.MatrixLaw τ where
  scalar (c : K) : p.eval .triv (fun _ : Unit => c) = τ.charge c
  mul (x y : Test X K) : p (x * y) = p x + p y
  nonneg (s : Finset X) : s.Nonempty → 0 ≤ w s
  direct : ∀ (s : Finset X) (hs : s.Nonempty)
    {α} [Finite α] (A : Format X α), A.On s → ∀ (t : Bool → α → K),
      p.eval ((Format.diag s hs).prod A) (fun z => t z.1 z.2) =
        soft (w s + τ.side) (fun b => p.eval A (t b))

open Classical in
/-- Movement with pair widths. -/
def Moves (p : Price X K) (w : Finset X → ℝ) : Prop :=
  ∀ {α β} [Finite α] [Finite β] (x y : X) (B : Format X β)
    (t : α × β → K), t ≠ 0 →
    p.eval ((Format.single y).prod B) t ≤
      p.eval ((Format.single x).prod B) t +
        ↑(w {x,y} * Real.log (Nat.card α))

namespace LocalInput

variable {p : Price X K} {τ : Tariff K} {w : Finset X → ℝ}

private lemma weak [Nonempty X] (h : LocalInput p τ w) : p.WeakLaw τ := by
  classical
  let c (s : Finset X) :=
    if hs : s.Nonempty then
      (w s + τ.side) * Real.log 2 + τ.side * (Format.diag (α := Bool) s hs).logKey
    else 0
  let := upgradeProof
  suffices g : p.Gauge τ c from g.weakLaw h.mul
  refine ⟨h.toMatrixLaw, ?_, ?_⟩
  · exact (h.scalar 1).trans τ.charge_one
  intro α _ s hs A hA t u z
  rw [h.mul,h.mul,h.mul,max_add_add_right,add_right_comm _ (p z) (↑_)]
  apply add_le_add_left
  let a (b : Bool) := if b then t else u
  have e : t+u = fun i => ∑ᶠ b, a b i := by
    ext; simp [a,finsum_eq_sum_of_fintype]
  rw [e]
  refine (h.toMatrixLaw.discard (Format.diag _ hs) A (fun z => a z.1 z.2)).trans ?_
  rw [h.direct s hs A hA a]
  unfold c
  rw [dite_eq_left hs, WithBot.coe_add, ← add_assoc]
  apply add_le_add_left
  simpa [Price.eval] using soft_le (add_nonneg (h.nonneg s hs) τ.side_nonneg)
    (f := fun b => p.eval A (a b))
    (show ∀ b, p.eval A (a b) ≤ max (p.eval A t) (p.eval A u)
      from fun | true => le_max_left .. | false => le_max_right ..)

private lemma width (h : LocalInput p τ w) (s : Finset X) (hs : s.Nonempty) :
    p.width τ s = w s := by
  have i := h.direct s hs (Format.triv (α := Unit)) (fun _ _ _ _ => trivial) (fun _ _ => 1)
  simp_rw [h.scalar,Tariff.charge_one] at i
  rw [soft_const (add_nonneg (h.nonneg s hs) τ.side_nonneg)] at i
  have j : p.eval (Format.diag s hs) (fun _ : Bool => 1) = ↑((w s + τ.side) * Real.log 2) := by
    trans p.eval ((Format.diag s hs).prod Format.triv) (fun _ : Bool × Unit => 1)
    · apply p.eval_equiv (Equiv.prodPUnit Bool).symm
      · intro x a b; simp
      · exact fun _ => rfl
    · simpa using i
  rw [Price.width, dite_eq_left hs, j, WithBot.unbotD_coe,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne', add_sub_cancel_right]

theorem upgrade [Nonempty X] (h : LocalInput p τ w) :
    p.WeakLaw τ ∧ (∀ s : Finset X, s.Nonempty → p.width τ s = w s) ∧
      (τ.side = 0 ∨ Moves p w → p.Law τ) := by
  classical
  refine ⟨h.weak, h.width, ?_⟩
  rintro (hn|hm)
  · exact h.weak.law_of_nonarch hn
  refine ⟨h.weak, fun s => ?_, ?_⟩
  · by_cases hs : s.Nonempty
    · rw [h.width s hs]; exact h.nonneg s hs
    simp [Price.width, hs]
  intro α β _ _ x y B t
  by_cases he : t = 0
  · rw [h.weak.bot_iff.mpr he]; exact bot_le
  rw [Price.gap, h.width _ (Finset.insert_nonempty ..)]
  exact hm x y B t he

end LocalInput

end OAI.NumberTheory.Langlands.Tensor.ScoreResults
