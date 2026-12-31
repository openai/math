module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Motion
public import OAI.NumberTheory.Langlands.LatticeModifications.RushWeather
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tune

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Funded.FinaleKit
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.PromoStationPlate

/-!
# Filming an appointment

* Shift air to the actual plate, on any synchronized deck.
* Finales.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

open Rush

namespace Pulp

variable {P : Pulp W} {g : Face}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {b : U.Branch V} {w : J → ℝ}

lemma OnDeck.play {d : Deck U} (h : P.OnDeck g d) (r : U.Playback V) :
    P.OnDeck g (d.play r) where
  ne := h.ne
  under := by
    classical
    refine ⟨(h.under.valid.sync_play r).right, h.under.nonempty.image _, ?_, ?_⟩
    · intro a ha; obtain ⟨x,hx,rfl⟩ := (Deck.mem_play r).mp ha
      exact h.under.shape x hx
    · intro a ha; obtain ⟨x,hx,rfl⟩ := (Deck.mem_play r).mp ha
      exact h.under.sub x hx
  covers a ha := by
    obtain ⟨x,hx,rfl⟩ := (Deck.mem_play r).mp ha
    exact h.covers x hx

lemma onDeck {R : Theme I} {A : R.Patch} {β : TempoBand U} {i : R.Pad U}
    (hi : A.Fits β g P.face i) (ne : g.Nonempty) :
    P.OnDeck g {i.card} where
  ne := ne
  under := by
    refine ⟨hi.valid, Finset.singleton_nonempty _, ?_, ?_⟩
    · intro a ha; rw [Finset.mem_singleton.mp ha]; exact ne.mono hi.pal.1
    · intro a ha; rw [Finset.mem_singleton.mp ha]; exact hi.pal.2
  covers a ha := by rw [Finset.mem_singleton.mp ha]; exact hi.pal.1

abbrev SeatPad (P : Pulp W) (U : UFrame I) := (P.seat.script.theme I).Pad U

lemma rankDeck {i : P.SeatPad U} {β : TempoBand U}
    (hi : (P.patch I).Fits β g P.face i) (ne : g.Nonempty) :
    P.RankDeck g {i.card} i.data :=
  ⟨onDeck hi ne,hi.works⟩

variable [VelocityKit.{0}] [Reamp.{0}] {pol : P.act.Polished}

abbrev degree (_P : Pulp W) : ℕ → ℕ := fun _ => S.clock.totalDim

abbrev toll (P : Pulp W) : Face → ℝ := _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.slotScale P.vol

abbrev terminal (P : Pulp W) (pol : P.act.Polished) :=
  (P.film pol).pad P.face P.t

variable [Serre.Available.{0}]

lemma Duty.actDeck_terminal (h : P.Duty pol) (sub : g ⊆ P.face) (ne : g.Nonempty)
    {e : ℝ} (he : 1 ≤ e) :
    P.ActDeck g {(P.terminal pol).card} (P.terminal pol).data (fun _ => e) := by
  have hi := (h.warm.site h.nonempty h.tempo h.fits he).pad sub
  exact ⟨onDeck hi ne,hi.works,.of_forall fun _ => he⟩

namespace Duty

variable (h : P.Duty pol)
include h

lemma goes (b : U.Branch V) (w : J → ℝ) :
    (P.shift pol b w).Goes (P.patch I) (P.target J) P.face P.toll :=
  .of_fuel (h.toFits.fueled U) (P.target_fueled V)
    (h.toFits.brief b).quotients (fun _ hd => h.passage b hd)

lemma lift [CableKit] (far : b.Far w)
    {d : Deck U} {m} (src : P.RankDeck g d m)
    {e : Deck V} (tgt : P.OnDeck g e) (sy : d.Sync b.base e) :
    ∃ n, P.ActDeck g e n w ∧ (P.shift pol b w).Air (P.seat.dials I)
      ((P.plate pol).buttons w) P.degree g m n (P.toll g) := by
  have k := h.ignited far
  have l := h.goes b w
  obtain ⟨n,ok,L⟩ := k.stable.board sy (l.passage src.under) src.ok
  have A : P.ActDeck g e n w := ⟨tgt,ok,far.lim.eventually (eventually_ge_atTop _)⟩
  exact ⟨n, A, k, (src.age h.toAwake).grown, (A.age h.toFits h.warm).grown, L,
    l.rate src.under tgt.under sy src.ok ok src.ne src.covers⟩

end Duty

abbrev step (P : Pulp W) (pol : P.act.Polished)
    (b : U.Branch V) (w : J → ℝ) :
    Shift (P.seat.years I) (staged b) ((P.film pol).finalYears w) :=
  P.shift pol _ _

abbrev pose (P : Pulp W) (J : Type) := (fun _ : J => P.t)

abbrev direct (P : Pulp W) (pol : P.act.Polished)
    (D : Depot W.bg.N.op) (g : Face) (b : U.Branch V) (w : J → ℝ) (i : P.SeatPad U) :=
  (P.film pol).direct D g P.face (P.pose J) w (P.step pol b w) i

lemma Duty.finale (h : P.Duty pol) (far : b.Far w) :
    (P.film pol).Finale ⊤ ⊤ (P.seat.dials I) (P.plate pol).dials P.degree (P.patch I)
      P.face (P.pose J) w (P.step pol b w) P.toll :=
  (h.warm.funded rfl h.tempo).finale_top (h.fits.const V) far.lim (h.dawn U)
    (h.toFits.fueled U) (h.toFits.brief (staged b))
    (h.ignited (far.post (stageStep V))) (fun _ hd => h.passage (staged b) hd)

end Pulp
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
