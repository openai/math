module

public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootCore
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Fountain
public import OAI.NumberTheory.Langlands.LatticeModifications.Scope

/-!
# Punctual OK for arithmetic records

The full eligibility can be expressed as a punctual predicate,
including the epoch tests of **all** subdecks. In particular,
it assembles through sampling.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Theme
open Supply Filter

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {S : Theme I} {d : Deck U} {e : Deck V} {x y : S.Records}

abbrev Patch.pull (A : S.Patch) (f : J → I) : (S.pull f).Patch :=
  fun j => A (f j)

abbrev Records.pull (x : S.Records) (f : J → I) : (S.pull f).Records :=
  fun j => x (f j)

namespace Patch

variable {A B : S.Patch}

/-- Checkable at each outer index. -/
structure PassesAt (A : S.Patch) (d : Deck U) (x : S.Records) (i : I) : Prop where
  tray : x.tray i = d.tray i
  scale : ∀ t ∈ (d.tray i).kit.tokens,
    (x.scale i).factor t = (A.scale i (d.tray i)).factor t
  on : (x.plan i).On (d.sigils i)
  checks (c : Deck U) : c ⊆ d → c.Nonempty →
    Agenda.Checks A.agenda (c.epoch.inn i) c.sigils x.plan

lemma ok_iff_passesAt : A.OK d x ↔ ∀ᶠ i in U.f, A.PassesAt d x i := by
  constructor
  · intro h
    have h1 : ∀ᶠ i in U.f, ∀ c ∈ d.powerset, c.Nonempty →
        Agenda.Checks A.agenda (Deck.epoch c |>.inn i) (Deck.sigils c) x.plan := by
      apply (eventually_all_finite d.powerset.finite_toSet).mpr
      intro c hc
      by_cases n : c.Nonempty
      · exact (h.checks c (Finset.mem_powerset.mp hc) n).mono fun _ k _ => k
      · exact .of_forall fun _ hn => absurd hn n
    filter_upwards [h.tray,h.scale,h.on,h1] with i t s o k
    exact ⟨t,s,o,fun c hc => k c (Finset.mem_powerset.mpr hc)⟩
  intro h
  exact ⟨⟨h.mono (fun _ p => p.on),fun _ s n => h.mono fun _ p => p.checks _ s n⟩,
    h.mono (fun _ p => p.tray),h.mono (fun _ p => p.scale)⟩

variable {f : J → I}

lemma sync_checks (sync : d.Sync f e) (n : d.Nonempty) (j : J) :
    Agenda.Checks (A.pull f).agenda (e.epoch.inn j) e.sigils (x.pull f).plan ↔
      Agenda.Checks A.agenda (d.epoch.inn (f j)) d.sigils x.plan := by
  let r : (e.epoch.inn j).Reindex (d.epoch.inn (f j)) := ⟨f,sync.epoch n j⟩
  have he : e.sigils = fun k => d.sigils (f k) := by
    ext k
    rw [Deck.sigils,Deck.sigils,sync.tray]
  rw [he]
  unfold Agenda.Checks
  refine forall_congr' fun m => ?_
  rw [← r.eventually_iff]

lemma sync_passesAt (sync : d.Sync f e) (j : J) :
    A.PassesAt d x (f j) ↔ (A.pull f).PassesAt e (x.pull f) j := by
  constructor
  · intro p
    refine ⟨p.tray.trans (sync.tray j), ?_, ?_, fun c s n => ?_⟩
    · rw [← sync.tray]
      exact p.scale
    · rw [Deck.sigils, ← sync.tray]
      exact p.on
    · have sy := sync.sub_right s
      have n' := sy.nonempty_iff.mpr n
      exact (sync_checks sy n' j).mpr (p.checks _ (Deck.select_subset _ _) n')
  intro p
  refine ⟨p.tray.trans (sync.tray j).symm, ?_, ?_, fun c s n => ?_⟩
  · rw [sync.tray]
    exact p.scale
  · rw [Deck.sigils,sync.tray]
    exact p.on
  · have sy := sync.sub_left s
    exact (sync_checks sy n j).mp (p.checks _ (Deck.select_subset _ _) (sy.nonempty_iff.mp n))

lemma ok_reindex (r : V.Reindex U) (sync : d.Sync r e) :
    A.OK d x ↔ (A.pull r).OK e (x.pull r) := by
  rw [ok_iff_passesAt,ok_iff_passesAt,← r.eventually_iff]
  exact eventually_congr (.of_forall fun _ => sync_passesAt sync _)

variable {K : J → Type} {W : ∀ j, UFrame (K j)}

lemma ok_sample (π : (V.bind W).Reindex U) {e : ∀ j, Deck (W j)}
    (sync : ∀ᶠ j in V.f, d.Sync (fun k => π ⟨j,k⟩) (e j)) :
    A.OK d x ↔ ∀ᶠ j in V.f, (A.pull fun k => π ⟨j,k⟩).OK (e j) (x.pull fun k => π ⟨j,k⟩) := by
  rw [ok_iff_passesAt, ← π.eventually_iff, V.eventually_bind]
  refine eventually_congr (sync.mono fun j sy => ?_)
  rw [ok_iff_passesAt]
  exact eventually_congr (.of_forall fun _ => sync_passesAt sy _)

/-- Control OK across change of patch. Keep the scales (on applicable trays);
test suites have equivalent pass condition at all epochs.
-/
structure Replaces (A B : S.Patch) (d : Deck U) : Prop where
  scale : ∀ᶠ i in U.f, ∀ t ∈ (d.tray i).kit.tokens,
    (A.scale i (d.tray i)).factor t = (B.scale i (d.tray i)).factor t
  checks (c : Deck U) : c ⊆ d → c.Nonempty → ∀ᶠ i in U.f, ∀ z,
    Agenda.Checks A.agenda (c.epoch.inn i) c.sigils z ↔
    Agenda.Checks B.agenda (c.epoch.inn i) c.sigils z

lemma Replaces.symm (h : A.Replaces B d) : B.Replaces A d where
  scale := h.scale.mono fun _ e _ ht => (e _ ht).symm
  checks c s n := (h.checks c s n).mono fun _ e z => (e z).symm

lemma Replaces.ok (h : A.Replaces B d) (hx : A.OK d x) : B.OK d x where
  on := hx.on
  tray := hx.tray
  scale := (hx.scale.and h.scale).mono fun _ e _ ht => (e.1 _ ht).trans (e.2 _ ht)
  checks c s n := ((h.checks c s n).and (hx.checks c s n)).mono fun _ e => (e.1 _).mp e.2

lemma Replaces.ok_iff (h : A.Replaces B d) : A.OK d x ↔ B.OK d x :=
  ⟨h.ok,h.symm.ok⟩

lemma replaces_of_eventuallyEq (h : ∀ᶠ i in U.f, A i = B i) :
    A.Replaces B d where
  scale := h.mono fun _ e _ _ => by rw [scale,scale,e]
  checks c _ _ := by
    filter_upwards [c.epoch.eventually_iff.mp h] with i hi z
    unfold Agenda.Checks
    refine forall_congr' fun _ => eventually_congr (hi.mono fun _ e => ?_)
    simp only [agenda,e]

lemma OK.congr (hx : A.OK d x) (h : ∀ᶠ i in U.f, x i = y i) : A.OK d y where
  on := (h.and hx.on).mono fun _ e => by rw [Records.plan,← e.1]; exact e.2
  tray := (h.and hx.tray).mono fun _ e => by rw [Records.tray,← e.1]; exact e.2
  scale := (h.and hx.scale).mono fun _ e => by rw [Records.scale,← e.1]; exact e.2
  checks c s n := by
    filter_upwards [hx.checks c s n, c.epoch.eventually_iff.mp h] with i hx hi
    apply hx.congr
    filter_upwards [hi] with j e
    rw [Records.plan,Records.plan,e]
    exact .refl _ _

/-- Canonical record on a tray. -/
def button (A : S.Patch) (t : I → Tray) : S.Records :=
  fun i => ⟨t i, (Agenda.autoPlan (A.agenda i)).repair, A.scale i (t i)⟩

lemma ok_button (v : d.Valid) (h : Agenda.Can A.agenda d) :
    A.OK d (A.button d.tray) :=
  write_ok ((h.thin v).repair v h)

lemma button_sync (sync : d.Sync f e) :
    (A.button d.tray).pull f = (A.pull f).button e.tray := by
  funext j
  rw [Records.pull,button,sync.tray]
  rfl

end Patch

lemma agree_reindex (r : V.Reindex U) (sync : d.Sync r e) :
    Agree d x y ↔ Agree e (x.pull r) (y.pull r) := by
  unfold Agree Agenda.Agree
  rw [← r.eventually_iff]
  simp only [sync.tray]

lemma agree_sample {K : J → Type} {W : ∀ j, UFrame (K j)}
    (π : (V.bind W).Reindex U) {e : ∀ j, Deck (W j)}
    (sync : ∀ᶠ j in V.f, d.Sync (fun k => π ⟨j,k⟩) (e j)) :
    Agree d x y ↔ ∀ᶠ j in V.f,
      Agree (e j) (x.pull fun k => π ⟨j,k⟩) (y.pull fun k => π ⟨j,k⟩) := by
  unfold Agree Agenda.Agree
  rw [← π.eventually_iff,V.eventually_bind]
  refine eventually_congr (sync.mono fun _ h => ?_)
  simp only [h.tray]

end OAI.NumberTheory.Langlands.LatticeModifications.Theme
