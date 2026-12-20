module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Tariff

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

/-- An exposure of f, including its current desk. -/
structure Shot (P : Setup F S) (f : α → A) where
  pre : Desk P α
  reveal : Reveal pre f

/-- Exposed entropy. -/
def Shot.e {f : α → A} (u : Shot P f) := u.pre.H f

/-- Exposure price. -/
def Shot.r {f : α → A} (u : Shot P f) := u.reveal.r

variable {I : Type} {W : I → Type}

/-- A tape exposing a given family within a finite set of indices. -/
structure Tape (x : Desk P α) (s : Finset I) (f : ∀ i, α → W i) where
  atIndex : ∀ i, Shot P (f i)
  k : Desk P α
  holds : Holds x k id
  step (i) : Holds x (atIndex i).pre id
  gone : ∀ i ∈ s, k.Vanish (f i)
  income : k.e + ∑ i ∈ s, (atIndex i).e = x.e
  cost : k.ht + ∑ i ∈ s, (atIndex i).r ≤ x.ht
  stamps (t : Ticket F α) (d : I → Arch F → ℝ) (hd : ∀ i σ, 0 ≤ d i σ) :
    k.liquid t + ∑ i ∈ s, postage (d i) * (atIndex i).e ≤
      x.liquid (t + ∑ i ∈ s, stamp (d i) (f i))
  paid (t : Exact α) (d : I → ℝ) (hd : ∀ i, 0 ≤ d i) :
    cold k t + ∑ i ∈ s, d i * (atIndex i).e ≤
      cold x (t + ∑ i ∈ s, Test.exact (d i) (f i))


namespace Tape

variable [Laws P]

theorem make (x : Desk P α) (s : Finset I) (f : ∀ i, α → W i) :
    Nonempty (Tape x s f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⟨fun i => ⟨x,x.reveal _⟩,x,.refl _,fun _ => .refl _, by simp,
      by simp,by simp,by simp,by simp⟩⟩
  | @insert i s hi ih =>
    obtain ⟨b⟩ := ih
    let r := b.k.reveal (f i)
    let v := Function.update b.atIndex i ⟨b.k,r⟩
    have here : v i = ⟨b.k,r⟩ := Function.update_self ..
    have there (j) (e : j ≠ i) : v j = b.atIndex j := Function.update_of_ne e ..
    have sum (g : ∀ j, Shot P (f j) → ℝ) :
        ∑ j ∈ insert i s, g j (v j) =
          g i ⟨b.k,r⟩ + ∑ j ∈ s, g j (b.atIndex j) := by
      rw [Finset.sum_insert hi,here]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun j hj =>
        congrArg _ (there j (by rintro rfl; contradiction)))
    refine ⟨⟨v,r.k,b.holds.comp r.holds,?_,?_,?_,?_,?_,?_⟩⟩
    · intro j
      by_cases h : j = i
      · rw [h,here]; exact b.holds
      rw [there j h]; exact b.step j
    · intro j hj
      rcases Finset.mem_insert.mp hj with h|m
      · rw [h]; exact r.kernel.vanish
      exact r.holds.gone (b.gone j m)
    · rw [sum (fun _ w => w.e), ←add_assoc]
      change r.k.e + b.k.H (f i) + _ = _
      rw [r.kernel.e,sub_add_cancel,b.income]
    · rw [sum (fun _ w => w.r),←add_assoc]
      exact (add_le_add_left r.kernel.ht' _).trans b.cost
    · intro t d hd
      rw [sum (fun j w => postage (d j)*w.e),Finset.sum_insert hi,←add_assoc t,←add_assoc]
      apply le_trans _ (b.stamps _ d hd)
      apply add_le_add_left
      exact (add_le_add_left (le_add_of_nonneg_right r.kernel.nonneg) _).trans
        (stamp_budget r t (hd i))
    · intro t d hd
      rw [sum (fun j w => d j*w.e),Finset.sum_insert hi,←add_assoc t,←add_assoc]
      apply le_trans _ (b.paid _ d hd)
      apply add_le_add_left
      rw [add_comm]
      exact r.kernel.subgradient _ (hd i) t

end Tape

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
