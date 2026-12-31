module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Radio.Match
public import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Radio.Signal
public import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Bridge

/-!
# Short masks, and coherences of amplified masks

On any antenna X, the pad amplifies a huge mask at X to one at the radio's
target. For short-window masks we characterize the charge to a wire signal
by the short-window stamp. For arbitrary masks the charge persists unchanged
when powering by an additional light wire.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tone

open CategoryTheory.Langlands
open Filter Mirror
open scoped Ac ENNReal


namespace Tuner

variable {g : Gear} {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
    {k : Clef g C} {B : g.N} {X : FB C} (x : Tuner k B X)

variable [Subsingleton (Eval C)] {D : g.N}

lemma power_beam (h : g.c.rank D = 1) {d} (a : Sb (win d X)) :
    beam (x.power D h).e.inv a = beam (k.J.mul B.op D.op).hom (beam x.e.inv a) := by
  rw [beam_beam]
  unfold power
  simp only [IsoA.trans_inv, Mor.seq_assoc]
  rfl

lemma sp_power (h : g.c.rank D = 1) (a : Sb (win g.c.W X)) :
    (x.power D h).sp a = g.c.wr (x.sp a) D := by
  apply (k.ramp _).injective
  apply OrderDual.ofDual.injective
  rw [k.spectator, ramp_sp, ramp_sp, power_beam]
  rfl

end Tuner

namespace Radio

open Hum

variable {I : Type} {g : I → Gear} {U : UFrame I}
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    {k : ∀ i, Clef (g i) (C i)} {v : Viewport U}
    {P : Wire g} {X : Aerial C} (x : Radio k v P X)

lemma big_sp (i) (h : (g i).c.W ≤ v.W i) (a) :
    x.big i ((x.tuner i).sp a) = beam (x.tuner i).e.inv ((up _ h).push a) := by
  rw [big, dite_eq_left h, Tuner.ramp_sp, beam_up]

variable [∀ i, Subsingleton (Eval (C i))] {D : Wire g}

lemma power_big (h : Light D) (i) (hi : (g i).c.W ≤ v.W i) (a) :
    (x.power D h).big i ((g i).c.wr a (D i)) =
      beam ((k i).J.mul (x.B i).op (D i).op).hom (x.big i a) := by
  rw [big, dite_eq_left hi, big, dite_eq_left hi, beam_up]
  exact congrArg ((up _ hi).push) ((k i).spectator a _)

variable (h : Light D)

/-- Further targeting by the bundle of D. -/
abbrev extra : Aerial.Watt x.target where
  target := (x.power D h).target
  gain := {
    bundle i := (k i).J (D i).op
    pos i := by rw [(k i).rank, show (g i).c.rank (D i) = 1 from h i]; exact one_pos }
  plug i := (k i).J.mul (x.B i).op (D i).op
  unit i := by
    change _ = x.target.unit i * len _ (win 1 ((k i).J (D i).op))
    rw [(k i).rank, show (g i).c.rank (D i) = 1 from h i, mul_one]
    exact x.unit_power h i

variable [Serre.Available.{0}]

lemma play_power (a : Sb (X.base v)) :
    (x.power D h).watt.play v a = (x.extra h).play v (x.watt.play v a) := by
  obtain ⟨a, rfl⟩ := (X.sound v).sub_surjective a
  rw [Aerial.Watt.play_sub, Aerial.Watt.play_sub, Aerial.Watt.play_sub]
  apply congrArg ((x.power D h).target.sub v)
  exact funext fun i => (x.tuner i).power_beam (h i) (a i)

lemma heard_power (a : Cut x.B) :
    (x.power D h).heard (carry a D) = (x.extra h).play v (x.heard a) := by
  unfold heard
  rw [Aerial.Watt.play_sub]
  apply Sound.sub_congr
  filter_upwards [x.fits] with i hi
  exact x.power_big h i hi (a i)

lemma signal_power (a : Cut P) :
    (x.power D h).signal (carry a D) = (x.extra h).play v (x.signal a) := by
  rw [signal, pull_power, heard_power]
  rfl

lemma eGap_signal_play_power (a : Cut P) (s : Sb (X.base v)) :
    (elen _).eGap ((x.power D h).signal (carry a D)) ((x.power D h).watt.play v s) =
      (elen _).eGap (x.signal a) (x.watt.play v s) := by
  rw [signal_power, play_power]
  exact (x.extra h).play_eGap v _ _

lemma eGap_play_signal_power (a : Cut P) (s : Sb (X.base v)) :
    (elen _).eGap ((x.power D h).watt.play v s) ((x.power D h).signal (carry a D)) =
      (elen _).eGap (x.watt.play v s) (x.signal a) := by
  rw [signal_power, play_power]
  exact (x.extra h).play_eGap v _ _

lemma eq_power {a : Cut P} {s : Sb (X.base v)} (eq : x.signal a = x.watt.play v s) :
    (x.power D h).signal (carry a D) = (x.power D h).watt.play v s := by
  rw [signal_power, play_power, eq]

variable (a : ∀ i, Sb (win (g i).c.W (X.bundle i)))

abbrev spread : Cut x.B := fun i => (x.tuner i).sp (a i)

variable (b : ∀ i, Sb (X.bus v i))
    (grow : ∀ᶠ i in U.f, ∀ h : (g i).c.W ≤ v.W i, b i = (up _ h).push (a i))
include grow

lemma play_up :
    x.watt.play v (X.sub v b) = x.heard (x.spread a) := by
  rw [Aerial.Watt.play_sub]
  refine Sound.sub_congr _ ?_
  filter_upwards [x.fits, grow] with i hi he
  unfold Aerial.Watt.patch
  rw [he hi]
  exact (x.big_sp i hi (a i)).symm

lemma eGap_signal_play_up (c : Cut P) :
    (elen _).eGap (x.signal c) (x.watt.play v (X.sub v b)) =
      edge U x.meter (x.spread a) (x.pull c) := by
  rw [x.play_up a b grow, signal, cost_heard]

lemma eGap_play_signal_up (c : Cut P) :
    (elen _).eGap (x.watt.play v (X.sub v b)) (x.signal c) =
      edge U x.meter (x.pull c) (x.spread a) := by
  rw [x.play_up a b grow, signal, cost_heard]

end Radio
end OAI.NumberTheory.Langlands.LatticeModifications.Tone
