module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Holds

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

/-- Cost of readings at cold depths. -/
def cold (x : Desk P α) (t : Exact α) := x.ctx.Q none 0 t

variable [Laws P]

theorem cold_zero (x : Desk P α) : cold x 0 = 0 :=
  x.ctx.Q_zero ..

theorem cold_mono (x : Desk P α) : Monotone (cold x) :=
  fun _ _ => x.ctx.Q_mono none 0

theorem cold_add (x : Desk P α) (t : Exact α) {d : ℝ} (h : 0 ≤ d) (f : α → A) :
    cold x (t + Test.exact d f) ≤ cold x t + d * x.H f := by
  apply x.ctx.Q_add_le none 0 t le_rfl h
  rw [Test.exact_shift,add_neg_cancel]
  apply le_trans _ Test.snd_le
  exact x.ctx.le_reveals (d := 0) (fun _ => le_rfl) (by simp)

theorem cold_sum (x : Desk P α) (t : Exact α)
    {I : Type} {W : I → Type} {d : I → ℝ} (s : Finset I) (h : ∀ i, 0 ≤ d i)
    (f : ∀ i, α → W i) :
    cold x (t + ∑ i ∈ s, Test.exact (d i) (f i)) ≤
    cold x t + ∑ i ∈ s, d i * x.H (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm (Test.exact ..),←add_assoc]
    refine (cold_add x _ (h i) _).trans ?_
    cash only [ih]


theorem cold_merge {c : Flow.Ctx P.flow} {x : Desk P c.Ω}
    (m : Merge c x) (t : Exact c.Ω) :
    cold x t = c.Q none 0 t := by
  have h := m.joint c none 0 0 (t.pull Prod.fst)
  rw [Flow.Ctx.Q_prod_fst,Flow.Ctx.Q_prod_fst] at h
  exact h

theorem cold_snd (x : Desk P α) (y : Desk P β) (t : Exact β) :
    cold (x.pair y) (t.pull Prod.snd) = cold y t := by
  rw [cold_merge (x.merge_pair y)]
  rw [x.ctx.zero_prod,Flow.Ctx.Q_prod_snd]
  rfl

/-- Stamp rates are Arch depths averaged with uniform weights. -/
def postage (d : Arch F → ℝ) := wt F * ∑ σ, d σ

/-- Ticket to reveal f at the given depths. -/
def stamp (d : Arch F → ℝ) (f : α → A) : Ticket F α :=
  fun σ => Test.exact (d σ) f

omit [Laws P] in
theorem stamp_budget {x : Desk P α} {f : α → A} (r : Reveal x f)
    (t : Ticket F α) {d : Arch F → ℝ} (h : ∀ σ, 0 ≤ d σ) :
    r.k.liquid t + r.r + postage d * x.H f ≤
      x.liquid (t + stamp d f) := by
  rw [postage,mul_assoc,Finset.sum_mul]
  simpa [Flow.Request.rebate] using! r.kernel.budget t d h ⟨∅,0,by simp⟩


end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
