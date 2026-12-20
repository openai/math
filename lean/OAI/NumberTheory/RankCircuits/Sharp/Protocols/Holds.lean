module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Desk
public import OAI.NumberTheory.RankCircuits.DeskTheory.Vanish
public import OAI.NumberTheory.RankCircuits.Cash.L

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


/-- Desk y receives x, reading the latter's symbol via p.
Only single-signal entropies tracked here. -/
structure Holds (x : Desk P α) (y : Desk P β) (p : β → α) : Prop where
  carry : x.Carries id y p
  bound {A : Type} (f : α → A) : y.H (f ∘ p) ≤ x.H f

namespace Holds

variable {x : Desk P α} {y : Desk P β} {z : Desk P γ} {p : β → α} {q : γ → β}

theorem refl (x : Desk P α) : Holds x x id := ⟨.refl x id,fun _ => le_rfl⟩

theorem comp (h : Holds x y p) (k : Holds y z q) : Holds x z (p ∘ q) :=
  ⟨h.carry.trans (k.carry.comp p),fun f => (k.bound _).trans (h.bound f)⟩

theorem signal (h : Holds x y p) (f : α → A) : x.Carries f y (f ∘ p) := h.carry.comp f

theorem gone (h : Holds x y p) {f : α → A} (a : x.Vanish f) :
    y.Vanish (f ∘ p) := a.carry (h.signal f)

variable [Laws P]


theorem of_dom (c : x.Carries id y p) (d : y.Dom p x id) : Holds x y p :=
  ⟨c,fun f => (d.comp f).le_ent⟩

theorem fst (x : Desk P α) (y : Desk P β) :
    Holds x (x.pair y) Prod.fst :=
  ⟨x.carry_fst y,fun f => (x.H_fst y f).le⟩

theorem snd (x : Desk P α) (y : Desk P β) :
    Holds y (x.pair y) Prod.snd :=
  ⟨x.carry_snd y,fun f => (x.H_snd y f).le⟩

end Holds

end Sharp.Protocols

namespace DeskTheory.Reveal
open Sharp.Protocols

variable {α A : Type}

theorem holds [Laws P] {x : Desk P α} {f : α → A} (r : Reveal x f) :
    Holds x r.k id := .of_dom r.kernel.carry r.kernel.dom

end DeskTheory.Reveal


namespace DeskTheory.Desk.Vanish
variable {α A B : Type} {x : Desk P α}

theorem entails {f : α → A} {g : α → B} (h : x.Vanish f)
    (e : ∀ a b, f a = f b → g a = g b) :
    x.Vanish g := by
  have := x.nonempty
  have k : g = (g ∘ Function.invFun f) ∘ f := by
    funext a
    exact e _ _ (Function.invFun_eq ⟨a,rfl⟩).symm
  rw [k]
  exact h.comp _

theorem e_zero [Laws P] (h : x.Vanish id) : x.e = 0 := h.H_zero

end DeskTheory.Desk.Vanish

end OAI.NumberTheory.RankCircuits
