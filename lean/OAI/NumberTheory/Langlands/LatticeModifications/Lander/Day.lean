module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Episode
public import OAI.NumberTheory.Langlands.LatticeModifications.Sprint

import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Advance

/-!
# Common race-day credentials
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander

open CategoryTheory.Langlands

open Supply Filter Costume Emission
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  {D : Vox R p C} {x : Tape P D}

open Custodian

/-- One shooting day at the races. Tray can live inside a larger recording,
but the zoom words on race masks must be the same for the entire trajectory. -/
structure Day (P : Plate l E s) (U : UFrame I) (f : Face) (T : I → Terrain l y)
    (t : Terrain l y) (e : I → ℝ) (m : I → s.Record) (B : Tray) (tray : I → Tray) :
    Prop where
  ci : U.CI
  climate : Terrain.Climate U f T t
  fits : Terrain.Fits f t
  local_fits : ∀ᶠ i in U.f, Terrain.Fits f (T i)
  width : ∃ k, 0 < k ∧ ∀ᶠ i in U.f, k ≤ e i
  race : B.Race U tray
  face : B.badges.face ⊆ f
  sound : ∀ᶠ i in U.f, (m i).Sound ∧ tray i ⊆ (m i).tray
  zoom {b} : b ∈ B.badges → ∀ i, Tape.filmZoom m i b = (tray i).badgeZoom b
  checks : Agenda.Checks (P.film.patch T).agenda U
    (fun i => (tray i).sigils) (fun i => (m i).plan)

namespace Day

variable {f : Face} {T : I → Terrain l y} {t : Terrain l y}
  {e : I → ℝ} {m : I → s.Record} {B : Tray} {tray : I → Tray}
  (h : Day P U f T t e m B tray)

include h

omit [GenericKit] in section

lemma micro {b} (hb : b ∈ B.badges) :
    (fun i => zoomMicro (Tape.filmZoom m i b)) = (fun i => (tray i).micro b) := by
  funext i
  rw [h.zoom hb]
  rfl

lemma on : Terrain.On U f B.badges (Tape.filmZoom m) := by
  have big : ∀ b ∈ B.badges, BigMicro U (fun i => zoomMicro (Tape.filmZoom m i b)) := by
    intro b hb
    rw [h.micro hb]
    exact h.race.flight.big _ hb
  refine ⟨h.face, ⟨big, ?_, Royal.canonical big (fun _ _ => rfl)⟩⟩
  intro a ha b hb eq ne
  let z (b) := fun i => zoomMicro (Tape.filmZoom m i b)
  change FasterChip U a.chip (z a) b.chip (z b) ∨ FasterChip U b.chip (z b) a.chip (z a)
  rw [show z a = _ from h.micro ha, show z b = _ from h.micro hb]
  exact h.race.flight.compare _ ha _ hb eq ne

lemma masked :
    ∀ᶠ i in U.f, (m i).Sound ∧ B.badges ⊆ (m i).tray.badges := by
  filter_upwards [h.sound,h.race.sync] with i s r
  rw [r.badges]
  exact ⟨s.1,Tray.badges_mono s.2⟩

lemma withZoom {A} (s : A ⊆ B.badges) (i) :
    A.withZoom (Tape.filmZoom m i) = A.withZoom (tray i).badgeZoom := by
  refine Finset.image_congr ?_
  intro b hb
  exact Prod.ext rfl (h.zoom (s hb) i)

lemma tested : Tape.Tested U P T m B.badges := by
  intro A s n
  filter_upwards [h.checks n,h.race.sync] with i c r
  refine c _ ?_
  rw [h.withZoom s]
  exact Finset.image_subset_image (show A ⊆ (tray i).badges from r.badges ▸ s)

lemma sprint [SprintKit] {q : Fuel} (pos : 0 < q.d) :
    B.Prices U (fun i => q.rates (T i).sched (tray i)) ∧
    ∀ᶠ i in U.f, q.Aligned (T i).sched (tray i) :=
  SprintKit.sprint h.race pos (h.climate.valid h.on).s.hues

lemma behind {A D} (a : A ⊆ B.badges) (d : D ⊆ B.badges)
    (k : lags B A D) :
    Terrain.Behind U (Tape.filmZoom m) A D := by
  intro j hj
  obtain ⟨b,hb,fast⟩ := (h.on.flight.mono a).fastest hj
  obtain ⟨hb₀,be⟩ := Badges.mem_atSlot.mp hb
  obtain ⟨c,hc,ce,g⟩ := k b hb₀
  have out : FasterChip U c.chip (fun i => zoomMicro (Tape.filmZoom m i c))
      b.chip (fun i => zoomMicro (Tape.filmZoom m i b)) := by
    rw [h.micro (d hc), h.micro (a hb₀)]
    exact (h.race.lags (a hb₀) (d hc)).mp g
  refine ⟨c, ?_, ?_⟩
  · exact Badges.mem_atSlot.mpr ⟨hc,ce.trans be⟩
  · intro b' hb'
    rcases eq_or_ne b' b with rfl | ne
    · exact out
    · exact out.trans (fast b' hb' ne)

end

variable {H : Fleet R p}

lemma morning (v : x.Auth H) :
    Spark.Morning (x.series m e) U H f T t B.badges := by
  have := h.ci
  exact v.morning h.climate h.fits h.local_fits h.on h.masked h.width h.tested

lemma rated [SprintKit] (v : x.Auth H) (pos : 0 < S.clock.totalDim)
    {A} (a : A ⊆ B.badges) :
    ∀ᶠ i in U.f, ((x.series m e i).stall (T i) (H.ore S) A (fun _ => ())).unit =
      ((H.ore S).rates (T i).sched (tray i)).unit A := by
  filter_upwards [(h.morning v).good,h.race.sync,(h.sprint (q := H.ore S) pos).2] with i g r align
  rw [align.unit rfl (show A ⊆ _ from r.badges ▸ a)]
  change ((x.series m e i).stamp A).factor *
    (T i).unit _ (A.withZoom (Tape.filmZoom m i)) = _
  rw [g.factor _ a,h.withZoom a,Terrain.unit_withZoom]
  rfl

omit h in
lemma replay_morning {r : I → s.Record} {flap : I → Option Tray}
    (u : Day P U f T t e (fun i => Tape.patch (r i) (flap i)) B tray)
    (eq : ∀ᶠ i in U.f, (r i).tray = (Tape.patch (r i) (flap i)).tray)
    (v : x.Auth H) :
    Spark.Morning (fun i => x.replay (r i) (e i) (flap i)) U H f T t B.badges := by
  have R := u.morning v
  refine {
    climate := R.climate
    valid := R.valid
    member := R.member
    width := R.width
    paid := ?_
    good := ?_ }
  · refine (eq.and R.good).mono fun j ⟨e,g⟩ => ?_
    refine x.wrap _ _ e (fun _ k => k.Good _ _) ?_
    rw [show r j = Tape.patch (r j) (flap j) from congrArg (fun T => ({ r j with tray := T })) e]
    exact g
  · intro A s n
    have p := R.paid A s n
    exact ⟨p.vol,p.catches⟩

end Day

namespace Shooting

variable {a : Shooting x U y} {f : Face} {i : I} {t : Terrain l y} {H : Fleet R p}

/-- Precursor of Episode. -/
structure Raced (a : Shooting x U y) (f : Face) (i) (t) : Prop where
  day : Day P (a.year i) f a.T t a.e a.back (a.d.tray i) a.d.tray
  equal : ∀ᶠ j in (a.year i).f, (a.m j).tray = (a.back j).tray

omit [LocalCore C] [SemTensor C] [TailTensor C] in
lemma raw {j} (e : (a.m j).tray = (a.back j).tray) :
    a.m j = a.back j := by
  have h := congrArg (fun T => ({ a.m j with tray := T })) e
  exact h

omit [LocalCore C] [SemTensor C] [TailTensor C] in
lemma Slated.zoom (h : a.Slated f) {b} (hb : b ∈ a.mask i) (j) :
    a.z j b = (a.d.tray j).badgeZoom b := by
  have l := Deck.tray_lane.mp (Tray.of_badge hb).1
  obtain ⟨p,hp,e⟩ := Deck.tray_lane (i := j) |>.mpr l
  show (a.back j).tray.zoom b.lane = (a.d.tray j).zoom b.lane
  rw [← e, Tray.zoom, Tray.zoom, (h.back j).1.lookup ((h.back j).2 hp),
      (h.under.valid.tray_names j).lookup hp]

omit [LocalCore C] [SemTensor C] [TailTensor C] in
lemma Slated.raced (h : a.Slated f) :
    ∀ᶠ i in U.f, ∀ t, a.Weather f i t → a.Raced f i t := by
  filter_upwards [h.under.race_on,h.under.valid.race,h.winter,a.epoch.eventually_iff.mp h.tray,h.checks]
    with i on race winter tray checks t w
  refine ⟨?_,tray.mono fun _ => And.left⟩
  exact {
    ci := on.1
    climate := w.climate
    fits := w.fits
    local_fits := winter.fits
    width := ⟨_,h.pos,.of_forall h.high⟩
    race := race
    face := on.2.face
    sound := tray.mono fun j ⟨e,v⟩ => ⟨raw e ▸ v, (h.back j).2⟩
    zoom := h.zoom
    checks := checks }

lemma Raced.morning (h : a.Raced f i t) (v : x.Auth H) :
    Spark.Morning a.series (a.year i) H f a.T t (a.mask i) :=
  h.day.replay_morning h.equal v

lemma Raced.episode [SprintKit]
    {Pch : Legend.Patch l} {dimmer : Finset ℕ → ℝ → ℝ}
    (h : a.Raced f i t) (v : x.Auth H) (pos : 0 < S.clock.totalDim)
    (eqp : ∀ j, Spark.Equipped (holders a.h j))
    (r : Spark.Results a.series (a.year i) a.T t (H.ore S) (a.mask i) Pch True dimmer) :
    a.Episode H Pch dimmer f i t where
  climate := h.day.climate
  fits := h.day.fits
  ci := h.day.ci
  morning := h.morning v
  equipped := eqp
  results := r
  behind := h.day.behind
  rated := h.day.rated v pos
  trusted G o := wallet_switch (r.hires trivial _ (.of_forall eqp) G o) id
    (fun _ => rfl) (fun u v => h.day.behind u.sub v.sub)

end Shooting
end Lander

end OAI.NumberTheory.Langlands.LatticeModifications
