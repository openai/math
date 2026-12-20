module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Tape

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

/-- A receipt for revealing mail, with refund rate ρ per unit exposed entropy.
This is in absolute units (not scaled, no lane normalization). -/
structure Receipt (x : Desk P α) (mail : α → A) (ticket : Ticket F α) (ρ : ℝ) where
  k : Desk P α
  income : ℝ
  holds : Holds x k id
  gone : k.Vanish mail
  balance : k.e + income = x.e
  refund : k.ht + ρ * income ≤ x.liquid ticket
  paid (t : Exact α) (d : ℝ) (hd : 0 ≤ d) :
    cold k t + d * income ≤ cold x (t + Test.exact d mail)

theorem Receipt.cap {x : Desk P α} [Laws P] {mail : α → A} {ticket ρ}
    (r : Receipt x mail ticket ρ) : r.income ≤ x.H mail := by
  have h := r.paid 0 1 zero_le_one
  rw [cold_zero,zero_add,zero_add,one_mul] at h
  exact h

/-- Preprocessing on tickets. -/
def prior (ticket : Ticket F α) (p : β → α) : Ticket F β :=
  fun σ => (ticket σ).pull p

/-- Message refinement is available on any desk. -/
def Refundable (P : Setup F S) (mail : α → A) (ticket : Ticket F α) (ρ : ℝ) :=
  ∀ {β} (y : Desk P β) (p : β → α), Nonempty (Receipt y (mail ∘ p) (prior ticket p) ρ)


omit [NumberField F] in
theorem prior_zero (p : β → α) : prior (0 : Ticket F α) p = 0 := by
  funext σ
  exact Test.zero_pull _

namespace Refundable

variable {mail : α → A} {ticket : Ticket F α} {ρ : ℝ}

theorem comp (h : Refundable P mail ticket ρ) (p : β → α) :
    Refundable P (mail ∘ p) (prior ticket p) ρ := by
  intro γ y q
  have e : prior (prior ticket p) q = prior ticket (p ∘ q) := by
    funext σ; simp [prior]
  rw [e]
  exact h y (p ∘ q)

variable [Laws P]

theorem zero (mail : α → A) : Refundable P mail 0 0 := by
  intro β y p
  rw [prior_zero]
  let r := y.reveal (mail ∘ p)
  refine ⟨⟨r.k,y.H (mail ∘ p),r.holds,r.kernel.vanish,?_,?_,?_⟩⟩
  · rw [r.kernel.e,sub_add_cancel]
  · rw [zero_mul,add_zero]
    exact (le_add_of_nonneg_right r.kernel.nonneg).trans r.kernel.ht'
  · intro t d hd
    rw [add_comm]
    exact r.kernel.subgradient d hd t

theorem assemble {J : Type} [Fintype J] {W : J → Type} (post : ∀ j, A → W j)
    (inj : Function.Injective fun a j => post j a)
    (d : J → Arch F → ℝ)
    (nn : ∀ j σ, 0 ≤ d j σ)
    (rate : ∀ j, postage (d j) = ρ)
    (reads : ∀ j σ, d j σ = 0 ∨ Test.exact (d j σ) (post j ∘ mail) ≤ ticket σ) :
    Refundable P mail ticket ρ := by
  intro β y p
  let msgs (j) := post j ∘ mail ∘ p
  obtain ⟨v⟩ := Tape.make y Finset.univ msgs
  refine ⟨⟨_,_,v.holds,?_,v.income,?_,?_⟩⟩
  · have h : v.k.Vanish (fun a j => msgs j a) := Desk.vanish_pi (fun j => v.gone j (Finset.mem_univ _))
    exact h.entails (fun _ _ e => inj e)
  · have h := v.stamps 0 d nn
    simp_rw [rate, ←Finset.mul_sum,zero_add] at h
    refine h.trans (Grading.liquid y fun σ => ?_)
    rw [Finset.sum_apply]
    apply Test.sum_le.mpr
    intro j _
    unfold stamp
    rcases reads j σ with h|h
    · rw [h]
      exact Test.exact_le.mpr fun _ _ a => congrArg _ (a.eq Test.snd_le)
    · have i := Test.pull_mono h p
      rw [Test.exact_pull] at i
      exact i.trans Test.fst_le
  · intro t b hb
    rw [Finset.mul_sum]
    refine (v.paid t (fun _ => b) (fun _ => hb)).trans (cold_mono y (add_le_add le_rfl ?_))
    exact Test.sum_le.mpr fun j _ => Test.exact_le.mpr fun _ _ a =>
      congrArg (post j) (a.eq le_rfl)

end Refundable

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
