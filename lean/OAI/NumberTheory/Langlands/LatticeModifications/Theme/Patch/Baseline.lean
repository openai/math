module

public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Punctual

/-!
# Deterministic default station

At the level of individual years. In particular the choice at a singleton
deck is insensitive (definitionally) to anything but the given request and
the singleton ticket.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Travel

namespace Theme.Patch

variable {I : Type} {U : UFrame I} {S : Theme I}

/-- Canonical point. -/
def landing (a : S.Patch) (F : Face) (t : Tempo U) (n : ℕ) : Plot.Point U S.Records :=
  ⟨t, n, a.button fun i => {(⟨t,F,n⟩ : Card U).ticket i}⟩

variable {a : S.Patch} {F : Face} {t : Tempo U} {d : Deck U}

theorem layout_singleton (a : S.Patch) (F : Face) (v : t.Valid) (n : ℕ) :
    (a.plot U F).Layout {⟨t,F,n⟩} :=
  ⟨Deck.valid_singleton _ v,
   by simp only [Finset.mem_singleton, forall_eq]; exact v,
   by simp, Finset.singleton_nonempty _⟩

theorem Can.button (h : a.Can U F) (g : (a.plot U F).Layout d) :
    (a.plot U F).Station d (a.button d.tray) :=
  ⟨g, ok_button g.valid (h _ g)⟩

theorem Can.landing (h : a.Can U F) (v : t.Valid) (n : ℕ) :
    (a.plot U F).Apt (a.landing F t n) := by
  have k := h.button (layout_singleton a F v n)
  have e (c : Card U) : ({c} : Deck U).tray = fun i => {c.ticket i} :=
    funext fun _ => Finset.image_singleton _ _
  rw [e] at k
  exact k

end Theme.Patch
end OAI.NumberTheory.Langlands.LatticeModifications
