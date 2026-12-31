module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Lineup
public import OAI.NumberTheory.Langlands.LatticeModifications.Reactor.Reception
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Literal
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Punctual
import OAI.NumberTheory.Langlands.LatticeModifications.Sprint
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Beat

/-!
# Valuable permits

Aim to provide actual ordinary
horizontal rank cuts over a roster. Here:

* value (shared horizontal agenda viability) as criterion for provision;
* from a positive measurement on just one assay of the issued cuts, earn
  `Heard`, even at another level.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith Supply Solo Billet Filter
set_option autoImplicit false


namespace Supply.Deck

private lemma some_badge (p : Ticket) (h : p.shape.Nonempty) (n : 0 < p.draft.n) :
    p.badges.Nonempty := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨r, hr⟩ : p.draft.auxWidths.Nonempty :=
    Finset.Nonempty.image ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩ _
  refine ⟨(Request.aux p.name c r 0).badge,
    Finset.mem_union_right _ (Finset.mem_union_left _ ?_)⟩
  exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_biUnion.mpr
    ⟨r, hr, Finset.mem_image_of_mem _ (Finset.mem_range.mpr n)⟩⟩

lemma Under.unary_assays {I : Type} {U : UFrame I} {k : Deck U} {f} (h : k.Under f) :
    ∀ᶠ i in U.f, ∃ w : Sigils, w ⊆ (k.tray i).sigils ∧ w.forget.slots.card = 1 := by
  obtain ⟨c, hc⟩ := h.nonempty
  filter_upwards [(h.valid.tempo c hc).design.tendsto.eventually
    (eventually_gt_atTop 0)] with i hi
  obtain ⟨b, hb⟩ := some_badge (c.ticket i) (h.shape c hc) hi
  have hsub : {b} ⊆ (k.tray i).badges :=
    Finset.singleton_subset_iff.mpr
      (Finset.mem_biUnion.mpr ⟨c.ticket i, Finset.mem_image_of_mem _ hc, hb⟩)
  refine ⟨Badges.withZoom _ _, Badges.withZoom_mono hsub, ?_⟩
  simp [Badges.slots]

lemma under_main (f : Face) (ne : f.Nonempty) :
    Under ({⟨mainTempo, f, 0⟩} : Deck _) f := by
  let := standardLaw
  refine ⟨valid_singleton _ StandardLaw.main_valid, Finset.singleton_nonempty _, ?_, ?_⟩
  · intro c h
    rw [Finset.mem_singleton.mp h]
    exact ne
  · intro c h
    obtain rfl := Finset.mem_singleton.mp h
    exact Finset.Subset.refl _

end Supply.Deck

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} {D : Type} {I : Type} {U : UFrame I} {k : Deck U}

namespace Solo.Pulp
variable [VelocityKit.{0}] {q : Pulp W} {g : Face} {m : (q.seat.script.theme I).Records}

lemma Viable.solve (v : q.Viable) (h : k.Under q.face) :
    ∃ m, (q.patch I).OK k m :=
  ⟨_, Theme.Patch.ok_button h.valid (v.can h)⟩

lemma Viable.request_rank (v : q.Viable) (h : k.Under q.face)
    (ne : g.Nonempty) (cover : k.Covers g) :
    ∃ m, q.RankDeck g k m :=
  let ⟨_, ok⟩ := v.solve h
  ⟨_, ⟨ne, h, cover⟩, ok⟩

open Reactor Legation

/-- One unary assay reached at the horizontal cut (after turning).
Speaker's level needn't be the level of this appointment! -/
lemma RankDeck.heard (r : q.RankDeck g k m) (v : q.Viable)
    {M : WireSys W.bg.N} (t : M.Emb q.out.sys)
    (h : ∃ᶠ i in U.f, ∃ w : Sigils, w ⊆ (m.tray i).sigils ∧
      w.forget.slots.card = 1 ∧ Reached t (q.turn (m.plan i w))) :
    Heard (S := S) (W := M)
      { o := q.out, l := q.l, y := q.y, turn := t, t := q.t }
      q.face := by
  refine ⟨I, U, k, r.under.valid, r.under.nonempty, (q.realize m).plan,
    (r.realize_ok v).toOK, ?_⟩
  apply (h.and_eventually r.ok.tray).mono
  rintro i ⟨⟨w, hw, one, reached⟩, tray⟩
  rw [tray] at hw
  change w ⊆ (k.tray i).badges.withZoom _ at hw
  have hs := Sigils.forget_mono hw
  rw [Badges.forget_withZoom] at hs
  refine ⟨_, hs, one, (Finset.image_subset_image hs).trans (r.under.race_face i), ?_⟩
  rw [Sigils.withZoom_forget hw]
  exact reached

lemma Viable.heard (v : q.Viable) :
    Heard (S := S) (W := q.seat.sys)
      { o := q.out, l := q.l, y := q.y, turn := q.turn, t := q.t }
      q.face := by
  have a := Deck.under_main _ v.nonempty
  obtain ⟨g, ne, cover⟩ := a.common
  obtain ⟨_, r⟩ := v.request_rank a ne cover
  apply r.heard v q.turn
  apply Eventually.frequently
  filter_upwards [a.unary_assays, r.ok.tray] with i h tray
  rw [tray]
  obtain ⟨w, sub, one⟩ := h
  exact ⟨w, sub, one, Reached.literal _ _⟩

end Solo.Pulp

namespace Civic

/-- Common agenda and reference for a roster. -/
structure Permit (L : Lineup W D) where
  ask : L.seat.script.Request
  ref : S.Leg → ℝ

variable {L : Lineup W D}

namespace Permit
variable (P : Permit L) (h : Face) (X : Col → S.clock.Color)

abbrev stay (d : D) : Stay W where
  toDonor := L.donor d
  seat := L.seat
  turn := L.turn d
  face := h
  ask := P.ask
  sched := Schedule.prefab P.ref X
  offset := P.ref

abbrev pulp (d : D) := (P.stay h X d).pulp (L.t X d)

abbrev patch (I : Type) : (L.seat.script.theme I).Patch := fun _ => P.ask

variable [VelocityKit.{0}]

def Valuable : Prop := ∀ d, (P.pulp h X d).Viable

variable {P h X} {m : (L.seat.script.theme I).Records}

lemma Valuable.solve [Nonempty D] (v : P.Valuable h X) (under : k.Under h) :
    ∃ m, (P.patch I).OK k m :=
  (v (Classical.ofNonempty : D)).solve under

/-- The horizontal solution passes at every donor, by literal specialization. -/
lemma Valuable.realize (v : P.Valuable h X) (under : k.Under h)
    (ok : (P.patch I).OK k m) (d : D) :
    ((P.pulp h X d).target I).OK k ((P.pulp h X d).realize m) :=
  let ⟨g, ne, cover⟩ := under.common
  have rank : (P.pulp h X d).RankDeck g k m := ⟨⟨ne, under, cover⟩, ok⟩
  rank.realize_ok (v d)

lemma Valuable.heard (v : P.Valuable h X) (d : D) :
    Reactor.Heard ((L.pack h X).row d) h :=
  (v d).heard

end Permit

end Civic
end OAI.NumberTheory.Langlands.LatticeModifications
