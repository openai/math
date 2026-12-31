module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Meter
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Currency
public import OAI.NumberTheory.Langlands.LatticeModifications.Capture

/-!
# Scalar comparison recordings

Arithmetic seam: assays recordable via capsule-cost comparison,
on individual arrays and evaluation sequences. Powered trials guarantee
these scalar comparisons can use trading books for a common antenna,
producing signal by countable capture.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Campaign Trial _root_.Topology

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {a : Trial w} {Ω : Type} [MeasurableSpace Ω] {x : Assay a.Pose Ω} {f : Fleet R p}

abbrev Trial.sizing (a : Trial w) (f : Fleet R p) :=
  a.unit (fun b => f.gears ((w.key b).setup S).chassis)

def Tracks (x : Assay a.Pose Ω) (e : a.I → Ω) (y : Audition a f) :=
  ∀ b, Airworthy b → ∀ z : x.arrays a.U.f,
    Tendsto (fun i => x.total b z i (e i) - y.capsule.cost a.viewport b z i)
      a.U.f (𝓝 0)

/-- Arithmetic condition. -/
structure Recordable (x : Assay a.Pose Ω) (f : Fleet R p) : Prop where
  meter : Meter x
  tier : x.tier = a.tier
  mass : x.mass = a.mass
  unit : x.unit = a.sizing f
  tracks (e) : ∃ y : Audition a f, Tracks x e y

namespace Recordable
variable (h : Recordable x f)
include h

lemma arrays : x.arrays a.U.f = rolls a.U a.mass (a.sizing f) a.tier := by
  unfold Assay.arrays
  rw [h.tier, h.mass, h.unit]
  rfl

lemma directed : DirectedOn (· ≤ ·) (x.arrays a.U.f) := by
  classical
  rw [h.arrays]
  exact fun _ hu _ hv => ⟨_, rolls.union (a.tierAt_mono _) a.mass_pos hu hv,
    fun _ => Finset.subset_union_left, fun _ => Finset.subset_union_right⟩

lemma sound : x.Sound a.U.f := by
  have ne : (x.arrays a.U.f).Nonempty := by rw [h.arrays]; exact ⟨_, rolls.empty⟩
  have := ne.to_subtype
  have : IsDirectedOrder (x.arrays a.U.f) := ⟨h.directed.directed_val⟩
  exact
    { probability := h.meter.prob
      mono := h.tier.symm ▸ a.tierAt_mono _
      mass_pos := h.mass.symm ▸ a.mass_pos
      unit_pos := h.unit.symm ▸ a.unit_pos _
      ne := ne
      directed := inferInstance }

end Recordable

variable [Serre.Available.{0}]

structure Recorder (x : Assay a.Pose Ω) (f : Fleet R p) where
  recording : Recordable x f
  ramp : Ramp a
  antenna : Antenna a
  artist : (a.I → Ω) → Audition a f
  music (e) : (artist e).Tuneful
  trading (e) : Trading antenna ((artist e).book (music e))
  tracks (e) : Tracks x e (artist e)

lemma Powered.recorder (pwr : Powered a f) (h : Recordable x f) :
    Nonempty (Recorder x f) := by
  obtain ⟨τ, goods⟩ := pwr.supply
  choose y g using h.tracks
  choose t s h' using fun e => goods (y e)
  exact ⟨⟨h, pwr.ramp.some, τ, y, t, fun e => ⟨pwr.ramp, s e, h' e⟩, g⟩⟩

namespace Recorder
variable (D : Recorder x f)

abbrev book e := (D.artist e).book (D.music e)
abbrev value q e := rk (a.purse (D.book e) q)

/-- Recording at this offer and fee produces a signal. Keep envelope
witnesses and evaluation value bound. -/
structure Plays (b : Price a.Pose) (q : a.Sky → ℝ) : Prop where
  air : Airworthy b
  shadows : Shadows a.U a.tier b q
  forms (e) : (D.book e).surface.Forms (a.purse (D.book e) q) (a.lane a.bank) q
  hears : ∃ Γ : Set (Set a.Point), Γ.Countable ∧
    ∀ e, Hears (D.book e) Γ (a.lane a.bank) q
  bound : ∃ c, ∀ e, D.value q e ≤ c

lemma roll (e) (z : x.arrays a.U.f) :
    z.val ∈ rolls a.U (D.artist e).capsule.mass (D.artist e).capsule.unit a.tier :=
  (show z.val ∈ rolls a.U a.mass (a.sizing f) a.tier from
    (Set.ext_iff.mp D.recording.arrays z.val).mp z.prop)

omit [GenericKit] [Serre.Available] in
private lemma through {g : Sample a.Pose → a.I → ℝ} {Γ cost}
    (cap : Capture a.U (x.arrays a.U.f) Γ g cost)
    {v : Sample a.Pose → a.I → ℝ}
    (eq : ∀ z : x.arrays a.U.f,
      Tendsto (fun i => v z i - g z i) a.U.f (𝓝 0)) :
    Capture a.U (x.arrays a.U.f) Γ v cost := by
  have tends z (hz : z ∈ x.arrays a.U.f) : ∃ c ∈ Set.Icc 0 cost, Tendsto (v z) a.U.f (𝓝 c) ∧
      Tendsto (g z) a.U.f (𝓝 c) := by
    obtain ⟨_, hc, hg⟩ := cap.converge z hz
    exact ⟨_, hc, by simpa using (eq ⟨z, hz⟩).add hg, hg⟩
  choose c hc tv tg using tends
  have same z hz := (tv z hz).limUnder_eq.trans (tg z hz).limUnder_eq.symm
  refine ⟨cap.registers, fun z hz => ⟨_, hc z hz, tv z hz⟩, ?_, ?_⟩
  · intro y hy z hz le
    dsimp only
    rw [same y hy, same z hz]
    exact cap.mono hy hz le
  · intro R sub ne dir reg u hu
    obtain ⟨z, hz, lt⟩ := cap.sharp R sub ne dir reg u hu
    exact ⟨z, hz, lt.trans_eq (same z (sub hz)).symm⟩

namespace Plays
variable {D} {b : Price a.Pose} {q : a.Sky → ℝ} (h : D.Plays b q)
include h

lemma signal : Signal a.U x b (D.value q) := by
  have := D.recording.meter.listener
  have := a.ci
  obtain ⟨_, ct, hear⟩ := h.hears
  refine reports_of_capture (L := x.total b)
    D.recording.sound.ne D.recording.directed ct h.bound
    fun e => through ?_ (D.tracks e _ h.air)
  rw [D.recording.arrays]
  exact Capsule.capture h.shadows (a.tierAt_mono _) (hear e) (h.forms e)

lemma files (e) (z : x.arrays a.U.f) : (D.book e).Files (rollTab b z.val) :=
  Capsule.files_roll (D.music e).valid a.viewport h.shadows.top (D.roll e z)

lemma dial_eq (z : x.arrays a.U.f) (e) :
    dial a.U x b z e = rk ((D.book e).take (rollTab b z.val)) :=
  tendsto_nhds_unique (h.signal.tendsto z e) (by
    simpa using (D.tracks e _ h.air z).add
      (Capsule.tendsto_roll (D.music e).valid a.viewport h.shadows.top (D.roll e z)))

lemma regular (r) : x.Regular a.U.f r b :=
  D.recording.meter.regular r h.signal

variable {b' : Price a.Pose} {q' : a.Sky → ℝ}

lemma merge (k : D.Plays b' q') :
    D.Plays (fun x => max (b x) (b' x)) (fun y => max (q y) (q' y)) where
  air := by
    obtain ⟨u, hu⟩ := h.air
    obtain ⟨v, hv⟩ := k.air
    refine ⟨max u v, fun z => ?_⟩
    dsimp only
    rcases max_choice (b z) (b' z) with e|e
    · rw [e]; exact le_max_of_le_left (hu z)
    · rw [e]; exact le_max_of_le_right (hv z)
  shadows := h.shadows.max k.shadows
  forms e := Surface.forms_env ⟨_, (h.forms e).max (k.forms e)⟩
  hears := by
    obtain ⟨_, c, a⟩ := h.hears
    obtain ⟨_, d, b⟩ := k.hears
    exact ⟨_, c.union d, fun e => (a e).max (b e)⟩
  bound := by
    obtain ⟨u, hu⟩ := h.bound
    obtain ⟨v, hv⟩ := k.bound
    refine ⟨u + v, fun e => le_trans ?_ (add_le_add (hu e) (hv e))⟩
    unfold value Trial.purse
    rw [((h.forms e).max (k.forms e)).env, ← rk_sup_add_rk_inf]
    exact le_add_of_nonneg_right (Snapshot.rk_bot.ge.trans (rk_mono bot_le))

end Plays
end Recorder
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
