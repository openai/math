module

public import OAI.NumberTheory.RankCircuits.Sharp.Test.Console
public import OAI.NumberTheory.RankCircuits.Flow.DPI

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.Sharp

open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Scene} {T : Tripods S} {P : Setup F S} {α β : Type}

open Real

/-- Ledger portion of a step. -/
structure Debit (x : Desk P α) (y : Desk P β) (prev : β → α) (cost : ℝ) :
    Prop where
  dom : y.Dom prev x id
  carry : x.Carries id y prev
  liquid (t : Ticket F α) : y.liquid (fun σ => (t σ).pull prev) ≤ x.liquid t
  loss : x.e - y.e ≤ cost

namespace Debit

variable {x : Desk P α} {y : Desk P β} {prev : β → α} {a b : ℝ}

lemma mono (h : Debit x y prev a) (le : a ≤ b) : Debit x y prev b :=
  { h with loss := h.loss.trans le }

lemma post {z : Desk P β} (h : Debit x y prev a) (g : Debit y z id b) :
    Debit x z prev (a+b) where
  dom := (g.dom.comp prev).trans h.dom
  carry := h.carry.trans (g.carry.comp prev)
  liquid t := by
    refine le_trans ?_ (h.liquid t)
    simpa only [Test.pull_id] using g.liquid (fun σ => (t σ).pull prev)
  loss := by cash [g.loss,h.loss]

lemma step (h : Debit x y prev a)
    (clear : ∀ v (s : Station K T y v) (h : s.u.R.Hue),
      s.u.Frozen h (prev ∘ s.sym) → s.u.Frozen h s.sym) :
    Step K T x y prev a :=
  { h with clear := clear }

lemma vertical {z : Desk P α} (h : Debit x z id a) :
    Step K T x z id a :=
  h.step (fun _ _ _ => id)


lemma flank [Angular P] (x : Desk P α) (G : Frame S) (n : G.M) (hn : n ≠ 0)
    (f : α → β) :
    ∃ y, Debit x y id (flankFee G n * Config.rangeLog f) ∧ y.Wall G n f := by
  obtain ⟨y,h⟩ := Angular.flank x G n hn f
  refine ⟨y,{h with liquid := fun t => ?_},h.wall⟩
  simp only [Test.pull_id]
  exact h.liquid t

lemma fresh [Grading P] (x : Desk P α)
    (γ : Type) [Finite γ] [Nonempty γ] :
    ∃ y : Desk P (γ × α), Debit x y Prod.snd (-log (Nat.card γ)) := by
  obtain ⟨p,e,ht⟩ := Grading.fresh (P := P) γ
  let c := p.ctx.prod x.ctx
  obtain ⟨y,h⟩ := Grading.merge c
  refine ⟨y, ?_, h.carry (.inr ()), ?_, ?_⟩
  · refine (h.dom _).trans ⟨fun a _ => ⟨a,rfl⟩, ?_⟩
    intro z _ f
    exact ((p.ctx.ent_assoc x.ctx z (fun t => f t.2.1 t.2.2)).trans <|
      p.ctx.ent_prod_snd (x.ctx.prod z) (fun a => f a.1 a.2)).le
  · intro t
    let r : ∀ i : c.I, Ticket F (c.desk i).1 := Sum.rec (fun _ => 0) (fun _ => t)
    have := h.liquid r
    have calcSum (f : c.I → Exact c.Ω) :
        ∑ i, f i = f (.inl ()) + f (.inr ()) := by
      rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    rw [Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_unique] at this
    simp only [calcSum] at this
    change y.liquid (fun w => (0 : Exact γ).pull _ + (t w).pull Prod.snd) ≤ p.ht + x.liquid t at this
    simpa only [Test.zero_pull, ht, zero_add] using this
  · have : y.e = p.e + x.e := (h.H id).trans (p.ctx.ent_prod x.ctx id id)
    rw [this,e]; cash


end Debit

end OAI.NumberTheory.RankCircuits.Sharp
