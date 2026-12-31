module

public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Table.TimeTable
import OAI.NumberTheory.Langlands.LatticeModifications.Scope
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Beat

/-!
# One-speed table

Availability for Rush.frame when Fast (e.g. with our standard ultrafilter).
And interpretation of the corresponding ordinary *joint* saturation
hypothesis: testing once for each one-speed word at that ultrafilter.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Legation.Table
open Supply Filter

variable {θ : UFrame ℕ}

private lemma tempo (h : Fast θ) :
    ∃ t : Tempo Rush.frame, t.Valid ∧ t.design.lo.Frozen Rush.pawn ∧
      ∀ i, Tendsto t.regime.seq (t.regime.lo.inn i).f θ.f := by
  obtain ⟨a, k, hk⟩ := h
  have v : Rush.tempo.Valid := standardLaw.main_valid.play _
  let t := { Rush.tempo with regime := { Rush.tempo.regime with
    seq := k ∘ Rush.tempo.regime.seq } }
  have e (i) : Tendsto t.regime.seq (t.regime.lo.inn i).f θ.f := hk
  refine ⟨t, ⟨v.design, ⟨v.regime.le, v.regime.frozen.comp k,
    .of_forall fun i => (e i).mono_right a⟩, v.separated⟩, ?_, e⟩
  exact .of_forall fun i =>
    show ∀ᶠ _ in (mainTempo.design.lo.inn i.2).f, Rush.pawn i = Rush.pawn i from
      .of_forall fun _ => rfl

/-- We can even take mixed decks (e.g., a palette and an enlargement)
on one tempo in the timetable. -/
theorem Fast.common_tempo (h : Fast θ) :
    ∃ t : Tempo Rush.frame, t.Valid ∧ t.design.lo.Frozen Rush.pawn ∧
      ∀ d : Deck Rush.frame,
        d.Valid → (∀ a ∈ d, a.tempo = t) → (clock θ).Annotates d := by
  obtain ⟨t, valid, freeze, zoom⟩ := tempo h
  refine ⟨t, valid, freeze, fun d v same c hc hn => ?_⟩
  have u := v.sub hc
  refine .of_forall fun i A sub => ⟨t.regime.seq, ?_, fun j b hb => ?_⟩
  · rw [Deck.epoch, same _ (hc (u.first_mem hn))]
    exact zoom i
  · obtain ⟨e, he, _, name⟩ := Deck.of_badge (sub hb)
    rw [← same _ (hc he)]
    exact u.zoom_seq he name j

theorem Fast.rushes (h : Fast θ) : (clock θ).Rushes := by
  obtain ⟨t, valid, _, same⟩ := h.common_tempo
  intro f hf
  let a : Card Rush.frame := ⟨t, f, 0⟩
  let d : Deck Rush.frame := {a}
  have v : d.Valid := Deck.valid_singleton _ valid
  have m : a ∈ d := Finset.mem_singleton_self _
  have n : d.Nonempty := ⟨_, m⟩
  refine ⟨d, ?_, ⟨v, n, ?_, ?_⟩, ?_⟩
  · apply same d v; simp [d, a]
  all_goals simp [Deck.Covers, d, a, hf]

open Tender

/-- One positive unary word to test at one speed.
The slot-by-slot proviso in distinctness is redundant here. -/
structure Sample (f : Face) (A : Badges) : Prop where
  face : A.face ⊆ f
  single : A.slots.card = 1
  exponents (a) : a ∈ A → ∀ b ∈ A, a.slot = b.slot → a ≠ b → a.chip.expo ≠ b.chip.expo

abbrev zoom (i : ℕ) : Badge → ℕ := fun _ => i

lemma Sample.rate {f : Face} {A : Badges} (s : Sample f A) (h : θ.f ≤ atTop) :
    Rate θ f A zoom := by
  have big : ∀ b ∈ A, BigMicro θ (fun i => (Terrain.lens (zoom i)).micro b) := by
    intro b _
    change Tendsto (fun i : ℕ => Real.exp 1 + (i + 1 : ℝ)) _ atTop
    exact (tendsto_atTop_add_const_left _ _
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).mono_left h
  refine ⟨⟨s.face, ⟨big, ?_, Royal.canonical big (fun _ _ => rfl)⟩⟩, s.single⟩
  exact fun a ha b hb e n =>
    (s.exponents a ha b hb e n).lt_or_gt.imp FasterChip.same FasterChip.same

lemma sample {I : Type} {U : UFrame I} {f : Face} {A : Badges} {z}
    (r : Rate U f A z) (q : (clock θ).permits U A z) : Sample f A := by
  obtain ⟨k, _, h⟩ := q
  refine ⟨r.face, r.single, fun a ha b hb e n => ?_⟩
  have c := r.flight.compare a ha b hb e n
  have w (a) (ha : a ∈ A) :
      (fun i => (Terrain.lens (z i)).micro a) = zoomMicro ∘ k :=
    funext fun i => congrArg zoomMicro (h i a ha)
  rw [w _ ha, w _ hb] at c
  rcases c with c | c
  · exact (c.resolve_right (FasterMicro.not_self _ _)).2.ne
  · exact (c.resolve_right (FasterMicro.not_self _ _)).2.ne.symm

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] {W : WireSys B.N} {D : Type}

def Saturates (θ : UFrame ℕ) (x : D → Row S W) (f : Face) : Prop :=
  ∀ A, Sample f A → ∃ m, ∀ d, (x d).Wins θ A zoom m

theorem Saturates.hydra {x : D → Row S W} {f : Face} (h : Saturates θ x f) :
    (clock θ).Hydra x f := by
  intro I U A z r q
  obtain ⟨m, g⟩ := h A (sample r q)
  obtain ⟨k, t, e⟩ := q
  have eq : lot A z = lot A zoom ∘ k :=
    funext fun i => Badges.withZoom_congr (e i)
  change ∃ y : Bid S (fun _ : I => W) (lot A z),
    ∀ d n, ∀ᶠ i in U.f, (x d).toll (lot A z i) n (y i)
  rw [eq]
  exact ⟨fun i => m (k i), fun d n => t.eventually (g d n)⟩

theorem clock_hydra (x : D → Row S W) (f : Face) (h : θ.f ≤ atTop) :
    (clock θ).Hydra x f ↔ Saturates θ x f :=
  ⟨fun g _ s => g θ _ _ (s.rate h) ⟨id, tendsto_id, fun _ _ _ => rfl⟩, Saturates.hydra⟩

omit [GenericKit] [VelocityKit] in
theorem omega_fast : Fast UFrame.omega :=
  ⟨UFrame.omega_le_atTop, id, tendsto_id⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Legation.Table
