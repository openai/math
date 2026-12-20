module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Core

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

namespace DeskTheory

variable {α β A : Type}

/-- Kernel and block outputs of a reveal. -/
structure Reveal (x : Desk P α) (f : α → A) where
  k : Desk P α
  r : ℝ
  kernel : Kernel x f k r
  block : ∀ (ε : ℝ), 0 < ε → Block x f r ε

namespace Desk

variable [Grading P] (x : Desk P α) (y : Desk P β)

/-- A chosen reveal. -/
@[irreducible] def reveal (f : α → A) : Reveal x f :=
  Classical.choice (show Nonempty _ from by
    obtain ⟨k,r,h,b⟩ := Grading.reveal x f
    exact ⟨⟨k,r,h,fun ε h => Classical.choice (b ε h)⟩⟩)

section Pair

/-- Merge two desks independently. -/
def pair : Desk P (α × β) := (Grading.merge (x.ctx.prod y.ctx)).choose

lemma merge_pair : Merge (x.ctx.prod y.ctx) (x.pair y) :=
  (Grading.merge _).choose_spec

attribute [irreducible] pair

lemma carry_fst : x.Carries id (x.pair y) Prod.fst := (x.merge_pair y).carry (.inl ())

lemma carry_snd : y.Carries id (x.pair y) Prod.snd := (x.merge_pair y).carry (.inr ())

lemma e_pair : (x.pair y).e = x.e + y.e :=
  ((x.merge_pair y).H id).trans (x.ctx.ent_prod y.ctx id id)

lemma H_fst (f : α → A) : (x.pair y).H (f ∘ Prod.fst) = x.H f :=
  ((x.merge_pair y).H _).trans (x.ctx.ent_prod_fst y.ctx f)

lemma H_snd (f : β → A) : (x.pair y).H (f ∘ Prod.snd) = y.H f :=
  ((x.merge_pair y).H _).trans (x.ctx.ent_prod_snd y.ctx f)

lemma liquid_pair (t : Ticket F α) (u : Ticket F β) :
    (x.pair y).liquid (fun w => (t w).pull Prod.fst + (u w).pull Prod.snd)
      ≤ x.liquid t + y.liquid u := by
  have h := (x.merge_pair y).liquid (fun
    | .inl _ => t
    | .inr _ => u)
  simp only [ctx, Flow.Ctx.prod, Flow.Ctx.single, Fintype.sum_sum_type, Fintype.sum_unique] at h
  exact h

lemma ht_pair : (x.pair y).ht ≤ x.ht + y.ht := by
  simpa [ht] using! x.liquid_pair y 0 0

end Pair

section Pi
variable {I : Type} [Fintype I] {A : I → Type} (z : ∀ i, Desk P (A i))

/-- Merge a family independently. -/
def pi : Desk P (∀ i, A i) :=
  (Grading.merge (.ofFamily fun i => (z i).bundle)).choose

lemma merge_pi : Merge (.ofFamily fun i => (z i).bundle) (pi z) :=
  (Grading.merge _).choose_spec

attribute [irreducible] pi

lemma carry_pi (i : I) : (z i).Carries id (pi z) (fun f => f i) :=
  (merge_pi z).carry i

lemma ht_pi : (pi z).ht ≤ ∑ i, (z i).ht :=
  (merge_pi z).ht

lemma e_pi : (pi z).e = ∑ i, (z i).e :=
  ((merge_pi z).H id).trans (Flow.Ctx.ent_inj _ Function.injective_id)

end Pi

end Desk
end DeskTheory

end OAI.NumberTheory.RankCircuits
