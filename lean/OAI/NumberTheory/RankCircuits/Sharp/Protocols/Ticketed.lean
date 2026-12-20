module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Swap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable [Laws P]
variable {x : Desk P α} {y : Desk P β} {p : β → α} {loss : ℝ}

/-- Sufficient for a signal to have full entropy. -/
theorem full_signal {X : α → A}
    (test : ∀ z : Desk P α, x.Carries id z id → z.Vanish X → z.e = 0) :
    x.H X = x.e := by
  let r := x.reveal X
  cash only [test _ r.kernel.carry r.kernel.vanish, r.kernel.e]

theorem upgrade_holds (h : Encoder.Upgrade x y p loss) : Holds x y p :=
  .of_dom h.carry h.dom

variable {I V : Type}

/-- Assemble a rig after a gate. -/
abbrev equip (h : Encoder.Upgrade x y p loss) (Y : β → A)
    {mail : α → B} {ticket : Ticket F α} {postage : ℝ}
    (r : Refundable P mail ticket postage)
    (sensor : I → α → V)
    (inj : Function.Injective fun a => (mail a,fun i => sensor i a)) :
    Rig P A I V where
  β := β
  y := y
  Y := Y
  M := B
  mail := mail ∘ p
  ticket := prior ticket p
  postage := postage
  sensor i := sensor i ∘ p
  refundable := r.comp p
  clears z f carry m s := by
    apply h.clear z f carry
    have k : z.Vanish (fun b i => sensor i (p (f b))) := Desk.vanish_pi s
    exact (m.prod k).entails (fun _ _ e => inj e)


/-- Cold budget via an auxiliary family of readings. -/
theorem cold_cap [Fintype I] {D : ℝ} (hd : 0 ≤ D) {d : I → ℝ} (h : ∀ i, 0 ≤ d i)
    {u M : ℝ} (pos : 0 ≤ u)
    {mail : α → B} (m : u * x.H mail ≤ M)
    {v : I → ℝ} {X : I → α → V} (c : ∀ i, u * x.H (X i) ≤ v i)
    {t : Exact α}
    (e : t ≤ Test.exact D mail + ∑ i, Test.exact (d i) (X i)) :
    u * cold x t ≤ D * M + ∑ i, d i * v i := by
  have i := cold_add x 0 hd mail
  rw [zero_add,cold_zero,zero_add] at i
  refine (mul_le_mul_of_nonneg_left ((cold_mono x e).trans
    ((cold_sum _ _ _ h _).trans (add_le_add i le_rfl))) pos).trans ?_
  rw [mul_add,mul_left_comm, Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left m hd) (Finset.sum_le_sum fun i _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (c i) (h i))

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
