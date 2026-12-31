module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Deck
public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionSector
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Punctual
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-!
# Positive Era appointments exist

Low API for invoking Plaza: given a viable stationary setting, singleton rank plans
at any valid tempo, palette and name. Apts do not require a prior choice of recipe.

Also the equivalence Apt ↔ RankDeck in this singleton case; handy to make clear
exactly what is being asked for (and supplied) at Era.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {W : Palace S}
  {I : Type} {U : UFrame I}

/-- A singleton appointment is an Apt exactly when it has ordinary rank receipts
and satisfies the tempo/palette constraints in RankDeck.
(The customer shape `g` need not coincide with the full appointment palette.) -/
theorem apt_iff_rankDeck {P : Pulp W} {g : Face} (hne : g.Nonempty)
    (i : (P.seat.script.theme I).Pad U) :
    (P.patch I).Apt g P.face i ↔ P.RankDeck g {i.card} i.data := by
  constructor
  · intro h
    obtain ⟨lo, hi⟩ : g ⊆ i.pal ∧ i.pal ⊆ P.face := h.pal
    refine ⟨⟨hne, ⟨h.valid, Finset.singleton_nonempty _, ?_, ?_⟩, ?_⟩, h.works⟩
    · intro c hc
      rw [Finset.mem_singleton.mp hc]
      exact hne.mono lo
    · intro c hc
      rw [Finset.mem_singleton.mp hc]
      exact hi
    · intro c hc
      rw [Finset.mem_singleton.mp hc]
      exact lo
  · intro h
    have pal : g ⊆ i.pal ∧ i.pal ⊆ P.face :=
      ⟨h.covers _ (Finset.mem_singleton_self i.card),
       h.under.sub _ (Finset.mem_singleton_self i.card)⟩
    refine ⟨⟨pal, h.under.valid, h.under.valid.tempo, ?_, ?_⟩, h.ok⟩
    · intro c hc
      rw [Finset.mem_singleton.mp hc]
      exact ⟨i.pal, pal, le_rfl, rfl⟩
    · exact ⟨i.card, Finset.mem_singleton_self _, rfl⟩

variable [VelocityKit.{0}]

/-- Era appointments using any licensed tempo, palette and name.
Thus in particular at countably incomplete frames with such a tempo. -/
theorem Viable.has_apt {P : Pulp W} (h : P.Viable)
    {t : Tempo U} (ht : t.Valid) (n : ℕ)
    {g G : Face} (hne : g.Nonempty) (lo : g ⊆ G) (hi : G ⊆ P.face) :
    ∃ m, (P.patch I).Apt g P.face ⟨G,t,n,m⟩ := by
  let c : Card U := ⟨t,G,n⟩
  let d : Deck U := {c}
  have on : P.OnDeck g d := by
    refine ⟨hne, ⟨Deck.valid_singleton c ht, Finset.singleton_nonempty _, ?_, ?_⟩, ?_⟩
    · intro k hk
      rw [Finset.mem_singleton.mp hk]
      exact hne.mono lo
    · intro k hk
      rw [Finset.mem_singleton.mp hk]
      exact hi
    · intro k hk
      rw [Finset.mem_singleton.mp hk]
      exact lo
  exact ⟨(P.patch I).button d.tray, (apt_iff_rankDeck hne _).mpr
    ⟨on, Theme.Patch.ok_button on.under.valid (h.can on.under)⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp
