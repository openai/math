module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Recorder.Playback
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Slate.Licensed.Duty
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Slate.Licensed.Dial

/-!
# The economic result

Putting together sampler doctrine, hearing, and measurement on the powered trial.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Campaign Trial _root_.Topology

variable [GenericKit.{0}] [Serre.Available.{0}] {K : LabelKit} {R : RateAtlas K}
  {a : Trial w} {Ω : Type} [MeasurableSpace Ω] {x : Assay a.Pose Ω} {f : Fleet R p}

variable [HaveLandings] [HaveLocale]

namespace Slate.Licensed

open Wall AG

variable {O : Layer (w.shape w.base)} {M : Farm O}
  {m : Slate a M} (h : m.Licensed) (D : Recorder x f)
include h

lemma plays (d) {b : Price a.Pose} (air : Airworthy b)
    (lim : ∀ z : a.Sky, Tendsto b z.f (𝓝 (m.fee d z))) :
    D.Plays b (m.fee d) where
  air := air
  shadows := ⟨
    by
      obtain ⟨_, bound⟩ := air
      exact fun _ => ⟨_, .of_forall fun y _ => (le_abs_self _).trans (bound y)⟩,
    fun z _ => lim z⟩
  forms e := h.forms (D.trading e) d
  hears := by
    obtain ⟨_, ct, hear⟩ := h.hears D.antenna D.ramp d
    exact ⟨_, ct, fun e => hear (D.trading e)⟩
  bound := by
    obtain ⟨c, cap⟩ := (h.soft d).above
    refine ⟨max c 0 * (w.sigma * m.rules.crop.gross m.L), fun e => ?_⟩
    simpa only [Recorder.value, gap_eq, sup_bot_eq, Snapshot.rk_bot, sub_zero] using
      h.cost_le (D.trading e) (h.forms (D.trading e) d) (le_max_right c 0)
        (fun _ hz => le_max_of_le_left (cap _ hz))

lemma line (d) : D.Line (m.prices d) (m.fee d) := by
  constructor
  intro t
  rw [← h.fee_shave]
  apply h.plays
  · obtain ⟨c, g⟩ := h.bounded d
    exact ⟨c + |t|, fun y => (abs_sub ..).trans (add_le_add (g y) le_rfl)⟩
  · rw [h.fee_shave]
    exact fun z => (h.tendsto d z).sub_const t

lemma plays_flat (t) : D.Plays (fun _ => t) (fun _ => t) := by
  rw [← h.fee_flat]
  apply h.plays
  · exact ⟨|t|, fun _ => le_rfl⟩
  · rw [h.fee_flat]; exact fun _ => tendsto_const_nhds

include D in
lemma read : m.Read x where
  relative r d e := (h.line D d).relative (h.line D e).plays r
  nonneg r d e := (h.line D d).nonneg (h.line D e).plays r 0
  absolute r := Recorder.upper (h.plays_flat D) r fun t i => h.flat_tail (D.trading i) t
  rank r d e u ask := (h.line D d).rank (h.line D e).plays r
    fun i => h.tail (D.trading i) d e u ask

end Slate.Licensed

theorem Powered.reads (pwr : Powered a f) (h : Recordable x f) : Reads a x :=
  let ⟨D⟩ := pwr.recorder h
  ⟨h.sound, fun _ license => license.read D⟩

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
