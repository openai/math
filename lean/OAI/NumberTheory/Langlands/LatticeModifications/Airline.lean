module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Transit
public import OAI.NumberTheory.Langlands.LatticeModifications.HatchWeather
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.StandardLaw.Main

/-!
# Arithmetic pose purchase prize

Occurring arithmetic activation at one evaluation, with
uniformity in all *subsequent* choices of years, palettes,
angles, decks, planning, etc.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open _root_.Filter Supply Lander Author
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}
    {I : Type} {U : UFrame I}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape P D} {H : Fleet R p}
    {b : Album x U} {border : Legend.Patch l}
    [Serre.Available.{0}]

namespace Author.Album

open Snap _root_.CategoryTheory DG Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

/-- Ticketed journey from an earlier unary palette to a larger visibility.
Both endpoints are independently chosen poses within the same final tempo.
Use `rides_with` below for a shared ticket when comparing several clients.
-/
structure Snap.Flight (border : Legend.Patch l)
    (f g : Face) (j : ℕ) (J : S.Jog) (a a' : b.Snap)
    (c : Seal.Mode) (r : ℝ)
    (ψ : (a.terminal f c).C ⟶ (a'.terminal f c).C) : Prop extends
    Transit border f g j J a a' c r ψ where
  admits_ticket : ∃ θ, a'.Ticket f g c 1 θ
  rides_with {θ} : a'.Ticket f g c 1 θ →
    (a.terminal f c).Passport ((a'.terminal g c).defer f.cone (f.route g)) (.id f) r
      (ψ ≫ θ) ∧
    Transmits border f g j J a a' c fun w z =>
      (ψ ≫ θ).collect r ((a'.terminal g c).late f.cone (f.route g) w) = z
  nondelayed : a'.Admits f g c →
    (a.terminal f c).Passport (a'.terminal g c) (f.route g) r
      (ψ ≫ a'.enter f g c) ∧
    Transmits border f g j J a a' c fun w z =>
      (ψ ≫ a'.enter f g c).collect r w = z

/-- Certification of a seat at the indicated palette.
`lights`: venue/bare interpretation;
`page`: pricing, including deposits on functioning rigs of this book
and wage laws on bare collections. -/
structure Snap.Airfare (border : Legend.Patch l) (f : Face) (a : b.Snap) : Prop where
  tempo : a.lastTempo.Valid
  lights (c) : (b.run.years.stage U).Lights c f a.m
  production : ((b.run.years.stage U).bill f a.m).Production f.cone
    (f.light (fun _ => S.clock.totalDim))
  page {j} {B : Forecourt l} (O : B.Stage f) : O.Active border a.t j →
    (a.angle j O).Page (fun _ => S.clock.totalDim)

/-- All seats and transports within one album.
Transport for unary slots; certification itself also for larger palettes.
-/
structure Airworthy (b : Album x U) (border : Legend.Patch l) : Prop where
  seats {f : Face} {y} (t : Terrain l y) (w : Tempo U) :
    f.Nonempty → Terrain.Fits f t → w.Valid →
    ∃ a : b.Snap, a.sight = ⟨_, t⟩ ∧ a.Lane f ∧ a.lastTempo = w
  service {f : Face} (a : b.Snap) : a.Lane f → Airfare border f a
  flies {f g : Face} {j} {J : S.Jog} (a a' : b.Snap) :
    a.Lane f → a'.Lane g → a.lastTempo = a'.lastTempo →
    f ⊆ g → f.slots = {j} → g.slots = {j} → J.Runs f a.t a'.t j →
    ∀ c : Seal.Mode, ∃ ψ, Snap.Flight border f g j J a a' c (J.settlement p) ψ

theorem Enlisted.airworthy [U.CI] [LocalCore C] [SemTensor C] [TailTensor C]
    [PrintLaw] [DayLaw] [BookLaw] [SealLaw]
    (h : b.Enlisted border) (sky : P.ClearSkies) :
    b.Airworthy border where
  seats _ _ ne fit w := h.seats fit ne _ w
  service a la := by
    obtain ⟨_, foc, _⟩ := la.focus
    have age := h.age foc la.nonempty la.covers
    have v := foc.under.valid
    exact ⟨v.tempo _ (v.last_mem foc.under.nonempty), age.lights, age.prod,
      fun _ active => h.page (la.admitted active)⟩
  flies a a' la la' tempo sub slots slots' jog c := by
    obtain ⟨ψ, t⟩ := h.transit la la' tempo sub slots slots'
      (sky.crosses h.warm la.fits (la'.mono sub la.nonempty).fits slots jog) jog c
    exact ⟨ψ, t, t.ticket,
      fun tk => ⟨t.ticket_passport tk, t.ticket_delivers tk⟩,
      fun adm => ⟨t.passport adm, t.delivers adm⟩⟩

end Author.Album

namespace Lander.Tape

variable [LocalCore C] [SemTensor C] [TailTensor C]

/--
At this actor, every legal choice of album year and width
works for every seat. `base` witnesses years, widths (all ≥ 1),
and valid tempos there.
-/
structure Airline (x : Tape P D) (H : Fleet R p) (border : Legend.Patch l) : Prop extends
    x.Mailbox H border where
  promise {I : Type} {U : UFrame I} [U.CI] (v : Hours U) :
    (toSlot.album v).Airworthy border
  base : ∃ (I : Type) (U : UFrame I), U.CI ∧ (∃ w : Tempo U, w.Valid) ∧
    ∀ W, 1 ≤ W → ∃ v : Hours U, v.W = W

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

theorem Mailbox.airline [PrintLaw] [DayLaw] [BookLaw] [SealLaw] [StandardLaw]
    (h : x.Mailbox H border) (sky : P.ClearSkies) :
    x.Airline H border where
  toMailbox := h
  promise v := (h.roster v).airworthy sky
  base := by
    have : mainU.CI := by unfold mainU; infer_instance
    exact ⟨_, mainU, inferInstance, ⟨_, StandardLaw.main_valid⟩,
      fun W le => ⟨Hours.byCI _ W le, rfl⟩⟩

end Lander.Tape
end OAI.NumberTheory.Langlands.LatticeModifications
