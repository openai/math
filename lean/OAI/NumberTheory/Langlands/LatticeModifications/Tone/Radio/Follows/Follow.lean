module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Radio.Signal

/-!
# Hearing rectangular products

The raw product test agrees eventually with the aerial one.
Passing to the huge window permits trimming.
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

variable {x} {Q R : Wire g} {Y Z : Aerial C} {y : Radio k v Q Y} {z : Radio k v R Z}
  {f : Pair P Q R} {d : Aerial.Sends x.target y.target z.target}

lemma Follows.listen (h : x.Follows y z f d) :
    ∀ᶠ i in U.f, ∀ a b c,
      (g i).c.Leads ((g i).g.rect a b) (f i) c ↔
        (d.raw v i).rel (x.note i a) (y.note i b) (z.note i c) := by
  filter_upwards [h, x.epic, y.epic, x.fits] with i hi ep eq fit a b c
  obtain ⟨w, comm, val⟩ := hi
  rw [note, note, note, big, big, big, dite_eq_left fit, dite_eq_left fit, dite_eq_left fit,
    Aerial.Sends.raw, prefArrow_up_rel, ← val]
  refine Iff.trans ?_ ((k i).leads w _ _ _)
  have mr (s t) := (g i).g.map_rect s t (x.q i) (y.q i)
  unfold Palet.Leads Palet.map
  unfold Palet.map at mr
  rw [← Mor.push_le_iff, ← Mor.seq_push, ← AF.map_seq, ← comm,
    AF.map_seq, Mor.seq_push, mr, ep.push_pull, eq.push_pull]


variable [Serre.Available.{0}] {m n p : I → ℝ}

lemma Follows.sends (h : x.Follows y z f d) (hm : m =ᶠ[U.f] x.meter)
    (hn : n =ᶠ[U.f] y.meter) (hp : p =ᶠ[U.f] z.meter) :
    (x.voice hm).Sends (y.voice hn) (z.voice hp) f (d.split v).ram := by
  intro a b c hr
  rw [voice_stamp, voice_stamp, voice_stamp, signal_eq, signal_eq, signal_eq]
  exact Sound.test_sub _ _ _ (d.raw v)
    ((h.listen.and hr).mono fun _ h' => (h'.1 ..).mp h'.2)


lemma Follows.receives (h : x.Follows y z f d) (hm : m =ᶠ[U.f] x.meter)
    (hn : n =ᶠ[U.f] y.meter) (hp : p =ᶠ[U.f] z.meter) :
    (x.voice hm).Receives (y.voice hn) (z.voice hp) f (d.split v).ram := by
  intro a b c hr
  rw [voice_stamp, voice_stamp, voice_stamp] at hr
  obtain ⟨u, t, w, hu, ht, hw, hk⟩ := Sound.test_lift _ _ _ (d.raw v) hr
  obtain ⟨a', ha', ha⟩ := x.restrict u
  obtain ⟨b', hb', hb⟩ := y.restrict t
  obtain ⟨c', hc', hc⟩ := z.restrict w
  refine ⟨a', b', c', (gain_meter _ hm).trans ?_, (gain_meter _ hn).trans ?_,
    (gain_meter _ hp).trans ?_, ?_⟩
  · exact (x.signal_le_iff ..).mp (ha.le.trans (inf_le_left.trans hu.le))
  · exact (y.signal_le_iff ..).mp (hb.le.trans (inf_le_left.trans ht.le))
  · exact (z.signal_le_iff ..).mp ((le_inf hw.ge (z.signal_le c)).trans hc.ge)
  filter_upwards [h.listen] with i hi
  apply (hi ..).mpr
  rw [ha', hb', hc']
  have h₁ := (hi ⊥ ⊤ ⊥).mp (by rw [Gadget.bot_rect, Palet.Leads, Palet.map, Mor.push_bot])
  have h₂ := (hi ⊤ ⊥ ⊥).mp (by rw [Gadget.rect_bot, Palet.Leads, Palet.map, Mor.push_bot])
  rw [note_top] at h₁ h₂
  let r := d.raw v i
  exact r.sup_left (r.sup_right (r.out (hk i) le_sup_left)
      (r.mono h₂ le_top le_rfl le_sup_right))
    (r.mono h₁ le_rfl le_top le_sup_right)

end Radio
end OAI.NumberTheory.Langlands.LatticeModifications.Tone
