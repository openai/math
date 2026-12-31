module

public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Loupe
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Under
import OAI.NumberTheory.Langlands.LatticeModifications.Scope
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Race

/-!
# Trials on deck timelines
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

open Supply
open Filter Topology
variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable {d : Deck U}

theorem poolFace {f : Face} (hd : d.Under f) (i : I) :
    (design d i).pool.face ⊆ f := by
  rintro c hc
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨a, ha, h, -⟩ := Deck.of_badge (D := d) (i := i) hb
  exact hd.sub a ha (Ticket.badge_spec h).2.1

theorem distinct (d : Deck U) (i : I) :
    Set.InjOn Badge.exp ((design d i).pool : Set Badge) :=
  fun _ a _ b => Tray.exp_injective a b

lemma calibrated {f : Face} (hd : d.Under f) :
    ∀ᶠ i in U.f, (design d i).Calibrated f := by
  obtain ⟨a, ha⟩ := hd.nonempty
  filter_upwards [hd.valid.race, hd.valid.zoom_fresh ha] with i r fresh
  refine ⟨⟨_,fresh⟩,poolFace hd _, distinct d _, r.flight.big, ?_⟩
  intro x hx y hy ne
  change x ∈ (d.tray i).badges at hx
  rcases Tray.lags_total hx hy ne with e|e
  · exact .inr ((r.lags hx hy).mp e)
  · exact .inl ((r.lags hy hx).mp e)

/-- The exam is passed by every OK plan. -/
theorem exam {S : I → Script} {q : ∀ i, Agenda (S i)}
    {x : ∀ i, (S i).Plan}
    (hd : d.Valid) (hne : d.Nonempty) (ok : Agenda.OK q d x) :
    ∀ᶠ i in U.f, (design d i).Exam q x := by
  filter_upwards [ok.checks d (by rfl) hne, hd.sigils_eventually] with i c e
  intro A a n
  filter_upwards [c n, e] with j u v
  apply u
  change _ ⊆ d.sigils j
  rw [v]
  exact Badges.withZoom_mono a

section mainTempo

/-- Decks on the base calendar (one zoom at each design). -/
structure BaseCalendar (d : Deck mainU) : Prop where
  valid : d.Valid
  nonempty : d.Nonempty
  main : ∀ a ∈ d, a.tempo = mainTempo

namespace BaseCalendar

variable {d : Deck mainU} (h : BaseCalendar d)
include h

lemma epoch : d.epoch = mainMid := by
  unfold Deck.epoch
  rw [h.main _ (h.valid.first_mem h.nonempty)]
  rfl

lemma frame (i : MainIdx) : (design d i).frame = mainMid.inn i := by
  unfold design; rw [h.epoch]

lemma eventually_iff (i : MainIdx) (P : MainIdx → Prop) :
    (∀ᶠ j in (design d i).f, P j) ↔ ∀ᶠ n in UFrame.omega.f, P (i.1,n) := by
  unfold Loupe.f; rw [h.frame]; rfl

lemma zoom (i j : MainIdx) {a : Badge} (ha : a ∈ (design d i).pool) :
    (design d i).zoom j a = j.2 := by
  obtain ⟨b,hb,-,k⟩ := Deck.of_badge (D := d) (i := i) ha
  have := h.valid.zoom_seq hb k j
  rw [h.main _ hb] at this
  exact this

lemma microscope (i : MainIdx) {a : Badge} (ha : a ∈ (design d i).pool) :
    (design d i).microscope a = fun j => zoomMicro j.2 := by
  funext j
  exact congrArg zoomMicro (h.zoom _ _ ha)

lemma faster_iff (i : MainIdx) {a b : Badge}
    (ha : a ∈ (design d i).pool) (hb : b ∈ (design d i).pool) :
    (design d i).faster a b ↔ a.exp < b.exp := by
  unfold Loupe.faster
  rw [h.microscope i ha, h.microscope i hb]
  simp only [FasterChip, FasterMicro.not_self, or_false, true_and, Badge.expo_chip, Rat.cast_lt]

lemma fixed (t : Draft) (m n : ℕ) :
    design d (t,m) = design d (t,n) := by
  have k : (d.tray (t,m)).eraseZoom = (d.tray (t,n)).eraseZoom := by
    unfold Tray.eraseZoom Deck.tray
    rw [Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro a ha
    simp only [Function.comp_apply, Card.ticket, h.main _ ha]
    rfl
  unfold design
  rw [h.epoch, ← Tray.badges_eraseZoom (d.tray (t,m)), k, Tray.badges_eraseZoom]
  rfl

/-- For assertions at almost all designs, the inner argument of `design`
doesn't matter here. -/
lemma main_iff (P : Loupe MainIdx → Prop) :
    (∀ᶠ i in mainU.f, P (design d i)) ↔ ∀ᶠ t in Draft.frame.f, P (design d (t,0)) := by
  change (∀ᶠ t in Draft.frame.f, ∀ᶠ n in UFrame.omega.f, P (design d (t,n))) ↔ _
  exact eventually_congr (.of_forall fun t =>
    (eventually_congr (.of_forall fun n => by rw [h.fixed t n 0])).trans eventually_const)

end BaseCalendar

end mainTempo

end OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

/-!
## Interleaved speeds

Fixed design. Besides the single-knob case at rank, some comparison
stations (promoting a salary) can be over interleaved epochs.
Here we spell out how the microscope uses a chain of knobs, with the
earlier knobs frozen and the later ones fresh in the sense of epochs.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

open Supply
open Filter Topology
variable {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Loupe

/-- Zoom knobs taken at a chain of epochs within the fixed design.

Thus we can unroll a limit over a fixed design into an iterated limit,
with later zooms tending to infinity after all earlier ones are fixed.
Taking limits in stages this way allows varying fibers of later stages
(dependence on earlier choices).
-/
def Interleaved (L : Loupe I) : Prop :=
  ∃ e : L.pool → L.frame.Epoch,
    (∀ a : L.pool, ∀ᶠ i in L.f, Tendsto (fun j => L.zoom j a) ((e a).inn i).f atTop) ∧
    (∀ a b, (e a = e b ∧ ∀ j, L.zoom j a = L.zoom j b) ∨
            (e a ≤ e b ∧ (e b).Frozen (fun j => L.zoom j a)) ∨
            (e b ≤ e a ∧ (e a).Frozen (fun j => L.zoom j b)))

end Loupe

variable {d : Deck U}

private lemma existsRestriction (E F : U.Epoch) (h : E ≤ F) :
    ∀ᶠ i in U.f, ∃ e : (E.inn i).Epoch, e.inn = F.inn := by
  filter_upwards [UFrame.Epoch.refine h, E.eventually_iff.mp F.fixed] with i a b
  exact ⟨⟨F.inn, a _, b⟩, rfl⟩

private lemma extEpoch {E F : U.Epoch} (h : E.inn = F.inn) : E = F := by
  cases E; cases F; congr

theorem interleaved (hd : d.Valid) :
    ∀ᶠ i in U.f, (design d i).Interleaved := by
  let r (a : d) := a.1.tempo.regime
  let fiber i := d.epoch.inn i
  have h1 : ∀ᶠ i in U.f, ∀ a : d, ∃ e : (fiber i).Epoch, e.inn = (r a).lo.inn :=
    eventually_all.mpr fun a => existsRestriction _ _ (hd.epoch_le a.2)
  have h2 : ∀ᶠ i in U.f, ∀ a, ∀ᶠ j in (fiber i).f,
      Tendsto (r a).seq ((r a).lo.inn j).f atTop :=
    eventually_all.mpr fun a =>
      d.epoch.eventually_iff.mp (hd.tempo _ a.2).regime.fresh
  have h3 : ∀ᶠ i in U.f, ∀ a b, (r a).hi ≤ (r b).lo →
      ∀ᶠ j in (fiber i).f, ∀ᶠ k in ((r b).lo.inn j).f,
        ((r a).lo.inn k, (r a).seq k) = ((r a).lo.inn j, (r a).seq j) := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases h : (r a).hi ≤ (r b).lo
    · have q : (r a).Valid := (hd.tempo _ a.2).regime
      have := d.epoch.eventually_iff.mp
        ((UFrame.Epoch.Frozen.pair q.le q.frozen).mono h)
      exact this.mono fun _ u _ => u
    · exact .of_forall fun _ k => absurd k h
  filter_upwards [h1,h2,h3] with i u v w
  choose e he using u
  let L := design d i
  have names : ∀ x : L.pool, ∃ a, (fun j => L.zoom j x) = (r a).seq := by
    intro x
    obtain ⟨a,ha,-,h⟩ := Deck.of_badge (D := d) (i := i) x.2
    exact ⟨⟨a,ha⟩, funext (hd.zoom_seq ha h)⟩
  choose c hc using names
  change L.Interleaved
  refine ⟨fun x => e (c x), ?_, ?_⟩
  · intro x
    change ∀ᶠ j in (fiber i).f, Tendsto _ ((e (c x)).inn j).f atTop
    rw [hc, he]
    exact v _
  have cmp (a b) (h : (r a).hi ≤ (r b).lo) :
      e a ≤ e b ∧ (e b).Frozen (r a).seq := by
    have q : (e b).Frozen (fun j => ((e a).inn j, (r a).seq j)) := by
      unfold UFrame.Epoch.Frozen
      rw [he, he]; exact w a b h
    exact ⟨q.comp Prod.fst, q.comp Prod.snd⟩
  intro x y
  rw [hc x, hc y]
  by_cases h : r (c x) = r (c y)
  · exact .inl ⟨extEpoch (by rw [he, he, h]), fun j => by
      rw [congrFun (hc x) j, congrFun (hc y) j, h]⟩
  right
  rcases hd.chain _ (c x).2 _ (c y).2 with b|b
  · exact .inl (cmp _ _ (Or.resolve_left b.1.2 h).1)
  · exact .inr (cmp _ _ (Or.resolve_left b.1.2 (Ne.symm h)).1)

end OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

/-!
## Single-zoom microscope

Any pool with pairwise distinct badge exponents. Single zoom knob on
the base calendar.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

open Supply
open Filter Topology
variable {I J : Type} {U : UFrame I} {V : UFrame J}

/-- Standard setting for a pool of extra badges at design `t`. -/
def bench (t : Draft) (A : Badges) : Loupe MainIdx :=
  ⟨mainMid.inn (t,0), A, fun i _ => i.2⟩

/-- Acceptable pool for calibration under `f`. -/
structure Spaced (f : Face) (A : Badges) : Prop where
  sub : A.face ⊆ f
  distinct : Set.InjOn Badge.exp (A : Set Badge)

lemma spaced {d : Deck U} {f : Face} (hd : d.Under f) (i : I) :
    Spaced f (design d i).pool :=
  ⟨poolFace hd i, distinct d i⟩

lemma bench_snd (t : Draft) (A : Badges) :
    Tendsto Prod.snd (bench t A).f atTop :=
  UFrame.omega_le_atTop

lemma bench_faster (t : Draft) (A : Badges) (a b : Badge) :
    (bench t A).faster a b ↔ a.exp < b.exp := by
  let m : MainIdx → Micro := fun j => zoomMicro j.2
  change FasterChip (bench t A).frame a.chip m b.chip m ↔ _
  simp only [FasterChip, FasterMicro.not_self, or_false, true_and, Badge.expo_chip, Rat.cast_lt]


lemma Spaced.calibrated {f : Face} {A : Badges} (h : Spaced f A) (t : Draft) :
    (bench t A).Calibrated f where
  ci := ⟨_,bench_snd t A⟩
  sub := h.sub
  distinct := h.distinct
  big _ _ := bigMicro_zoomMicro (bench_snd t A)
  separate _ x _ y n := by
    rw [bench_faster, bench_faster]
    exact lt_or_gt_of_ne (fun e => n (h.distinct x y e))

end OAI.NumberTheory.Langlands.LatticeModifications.AssayRun
