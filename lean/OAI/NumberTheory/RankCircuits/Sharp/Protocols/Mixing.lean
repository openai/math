module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Holds
public import OAI.NumberTheory.RankCircuits.Flow.Rank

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

/-- Sum signal on a product. -/
def join [Add A] (X : α → A) (Y : β → A) (p : α × β) :=
  X p.1 + Y p.2

variable [Laws P] [AddCommGroup A]

/-- Independent-sum entropy. -/
def combine (x : Desk P α) (X : α → A) (y : Desk P β) (Y : β → A) :=
  (x.pair y).H (join X Y)

namespace combine

open Flow (Deck)

variable (x : Desk P α) (X : α → A) (y : Desk P β) (Y : β → A)

theorem deck :
    combine x X y Y = (Deck.mk x.ctx 0 X + Deck.mk y.ctx 0 Y).ent := by
  rw [Flow.Deck.add_mk,Flow.Deck.ent_mk]
  exact (x.merge_pair y).H _

theorem comm : combine x X y Y = combine y Y x X := by rw [deck,deck,add_comm]

theorem left : x.H X ≤ combine x X y Y := by
  rw [deck]
  exact ((Flow.Deck.ent_mk ..).ge.trans (Flow.Deck.ent_le_add ..))

theorem right : y.H Y ≤ combine x X y Y := comm y Y x X ▸ left ..

theorem ruzsa (z : Desk P γ) (Z : γ → A) :
    y.H Y + combine x X z Z ≤ combine x X y Y + combine y (-Y) z Z := by
  rw [deck,comm x X y Y,deck,deck]
  change y.ctx.ent Y + _ ≤ _
  rw [←Flow.Deck.ent_mk y.ctx 0]
  exact Flow.Deck.ruzsa ..

variable {x y X Y}

theorem dom_left (h : x.Dom X y Y) (z : Desk P γ) (Z : γ → A) :
    combine x X z Z ≤ combine y Y z Z := by
  rw [combine,combine,(x.merge_pair z).H,(y.merge_pair z).H]
  exact h.2 z.ctx (fun a b => a + Z b)

theorem dom_right (h : x.Dom X y Y) (z : Desk P γ) (Z : γ → A) :
    combine z Z x X ≤ combine z Z y Y := by
  rw [comm,comm z Z]
  exact dom_left h z Z

theorem via_add {z : Desk P γ} {U V : γ → A} (h : z.Vanish (V-U)) :
    z.H U ≤ z.H V := by
  have e : z.H U ≤ z.H (fun c => (V c, (V-U) c)) := by
    apply z.ctx.ent_mono
    intro a b i
    obtain ⟨p,q⟩ := Prod.mk.inj i
    rw [Pi.sub_apply,Pi.sub_apply,p] at q
    simpa using q
  apply (e.trans (z.ctx.ent_pair_le ..)).trans_eq
  change z.H V + z.H (V-U) = _
  rw [h.H_zero,add_zero]

theorem via_right {U : β → A} (h : y.Vanish (Y-U)) :
    combine x X y U ≤ combine x X y Y := by
  apply via_add
  rw [show join X Y - join X U = (Y-U) ∘ Prod.snd by
    funext p; simp [join]]
  exact (Holds.snd x y).gone h

end combine

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
