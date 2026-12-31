module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Radio
public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Gain

/-!
# A radio gives a tunable voice

Use ambient pullback and clef duality before passage to the huge window.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tone
open Filter Mirror
open scoped Ac ENNReal


namespace Radio

open CategoryTheory.Langlands

open Hum

variable {I : Type} {g : I → Gear} {U : UFrame I}
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    {k : ∀ i, Clef (g i) (C i)} {v : Viewport U}
    {P : Wire g} {X : Aerial C} (x : Radio k v P X)

lemma epic : ∀ᶠ i in U.f, ((g i).c.ev.map (x.q i)).Epic := by
  filter_upwards [x.split] with i h
  obtain ⟨s, hs⟩ := h
  apply Mor.Epic.of_seq (f := (g i).c.ev.map s)
  rw [← AF.map_seq, hs, AF.map_aid]
  exact (Mor.IsIso.aid _).epic

lemma note_top (i) : x.note i ⊤ = ⊥ := by
  unfold note big
  split
  · rw [Mor.pull_top, TopHomClass.map_top, OrderDual.ofDual_top, Mor.push_bot]
  · rfl

lemma note_onto (i) (a) (ha : a ≤ x.note i ⊥) :
    ∃ b, x.note i b = a := by
  unfold note big at *
  split at ha
  · rename_i h
    let m := up (x.target.bundle i) h
    let b := ((k i).ramp (x.B i)).symm (.toDual (m.pull a))
    let q := (g i).c.ev.map (x.q i)
    have l : q.pull ⊥ ≤ b :=
      ((k i).ramp _).le_symm_apply.mpr <| by
        exact (m.pull_mono ha).trans_eq ((monic_up _ h).pull_push _)
    refine ⟨q.push b, ?_⟩
    rw [dite_eq_left h]
    change m.push (((k i).ramp _) (q.pull (q.push b))).ofDual = a
    rw [q.pull_bot] at l
    rw [q.pull_push, sup_eq_left.mpr l]
    unfold b
    rw [OrderIso.apply_symm_apply, OrderDual.ofDual_toDual, m.push_pull, inf_eq_left]
    exact ha.trans ((m.push_mono le_top).trans_eq m.push_top)
  · rename_i h
    exact ⟨⊥, by rw [dite_eq_right h, le_bot_iff.mp ha]⟩

variable [Serre.Available.{0}]

lemma cost_heard (a b : Cut x.B) :
    (elen _).eGap (x.heard a) (x.heard b) = edge U x.meter b a := by
  refine tendsto_nhds_unique ((x.target.sound v).tendsto_eGap _ _) ?_
  refine (gain_tendsto' (.of_forall x.meter_pos) _).congr' ?_
  filter_upwards [x.fits] with i hi
  unfold big
  rw [dite_eq_left hi, dite_eq_left hi, Mor.gap_gc, (monic_up ..).pull_push, (k i).cost]

lemma signal_cost (a b : Cut P) :
    (elen _).eGap (x.signal a) (x.signal b) = edge U x.meter b a := by
  rw [signal, signal, cost_heard]
  apply gain_congr
  filter_upwards [x.epic] with i hi
  unfold pull
  rw [← Mor.gap_gc, hi.push_pull]

lemma signal_top : x.signal ⊤ = ⊥ := by
  rw [signal_eq, ← (x.target.sound v).sub_bot]
  exact (x.target.sound v).sub_congr (.of_forall x.note_top)


variable {m : I → ℝ} (hm : m =ᶠ[U.f] x.meter)

def voice : Voice U m P (x.target.base v) where
  stamp := x.signal
  stamp_inf a b := by
    rw [signal_eq, signal_eq, signal_eq, Aerial.sub, ← Sound.sub_sup]
    apply Sound.sub_congr
    filter_upwards [x.fits] with i hi
    unfold note big
    rw [Pi.sup_apply, Pi.inf_apply, dite_eq_left hi, dite_eq_left hi, dite_eq_left hi,
      Mor.pull_inf, InfHomClass.map_inf, ← Mor.push_sup]
    rfl
  stamp_sup a b := by
    rw [signal_eq, signal_eq, signal_eq, Aerial.sub, ← Sound.sub_inf]
    apply Sound.sub_congr
    filter_upwards [x.fits, x.epic] with i hi epi
    unfold note big
    rw [Pi.inf_apply, Pi.sup_apply, dite_eq_left hi, dite_eq_left hi, dite_eq_left hi,
      epi.pull_sup, SupHomClass.map_sup, ← (monic_up ..).push_inf]
    rfl
  cost a b := (x.signal_cost a b).trans (gain_meter _ hm.symm)


lemma voice_stamp (a) : (x.voice hm).stamp a = x.signal a := rfl

/-- Materialize the restriction to the voice's range. -/
lemma restrict (a : ∀ i, Sb (x.target.bus v i)) :
    ∃ b : Cut P, (∀ i, x.note i (b i) = a i ⊓ x.note i ⊥) ∧
      x.signal b = x.target.sub v a ⊓ x.signal ⊥ := by
  choose b hb using fun i => x.note_onto i (a i ⊓ _) inf_le_right
  refine ⟨b, hb, ?_⟩
  rw [signal_eq, signal_eq, Aerial.sub, ← Sound.sub_inf]
  exact (x.target.sound v).sub_congr (.of_forall hb)


lemma tunable : (x.voice hm).Tunable := by
  intro a _ le
  obtain ⟨a, rfl⟩ := (x.target.sound v).sub_surjective a
  obtain ⟨b, _, hb⟩ := x.restrict a
  exact ⟨b, hb.trans (inf_eq_left.mpr le)⟩

lemma signal_le (a : Cut P) : x.signal a ≤ x.signal ⊥ :=
  le_sup_right.trans_eq <| by
    simpa only [voice_stamp, bot_inf_eq] using
      ((x.voice (m := x.meter) .rfl).stamp_inf ⊥ a).symm


lemma signal_onto {a : Sb (x.target.base v)} (h : a ≤ x.signal ⊥) :
    ∃ b, x.signal b = a :=
  x.tunable (.rfl) a (by rw [voice_stamp, signal_top]; exact bot_le) h

lemma signal_le_iff (a b : Cut P) :
    x.signal a ≤ x.signal b ↔ edge U x.meter b a = 0 := by
  rw [← signal_cost, (elen_faithful _).eGap_eq_zero]

/-- Scalar operation at a variable width. -/
abbrev step (s : I → ℝ) : Mor (x.target.base v) (x.target.base v) :=
  (x.target.sound v).map fun i => tau (s i) _

lemma signal_back (a : Cut P) (s : I → ℝ) :
    x.signal (fun i => (tau (s i) _).pull (a i)) = (x.step s).push (x.signal a) := by
  rw [signal_eq, signal_eq, Aerial.sub, step, ← Sound.sub_push]
  refine Sound.sub_congr _ ?_
  filter_upwards [x.fits] with i hi
  rw [note, note, big, big, dite_eq_left hi, dite_eq_left hi, ← Mor.seq_pull,
    ← tau_nat, Mor.seq_pull, (k i).back, ← Mor.seq_push, tau_nat, Mor.seq_push]


lemma signal_forward (a : Cut P) (s : I → ℝ) :
    x.signal (fun i => (tau (s i) _).push (a i)) =
      x.signal ⊥ ⊓ (x.step s).pull (x.signal a) := by
  apply eq_of_forall_le_iff
  intro c
  rw [le_inf_iff]
  refine (and_iff_right_of_imp (fun h => le_trans h (x.signal_le _))).symm.trans (and_congr_right fun h => ?_)
  obtain ⟨b, rfl⟩ := x.signal_onto h
  rw [← Mor.push_le_iff, ← signal_back, signal_le_iff, signal_le_iff, edge, edge]
  simp_rw [Mor.gap_gc]

lemma signal_floor (s : I → ℝ) :
    x.signal (fun i => Depths.D (s i) _) = x.signal ⊥ ⊓ (x.step s).ker := by
  simpa only [Pi.top_apply, Mor.push_top, signal_top, Mor.pull_bot, tau_range] using x.signal_forward ⊤ s

end Radio
end OAI.NumberTheory.Langlands.LatticeModifications.Tone
