module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Dancer.Beat
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Aperture

/-!
# A universal corner probe

Spigot choices indexed by shrinking packet and finitely many
simultaneous trims on the parameter limb.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hum
open Filter Mirror
open scoped Ac ENNReal

open Crystal MeasureTheory Set
open scoped Pointwise Topology


namespace Dancer

variable {I : Type} {g : I → Gear} {U : UFrame I}
  {X Y Z : Wire g} {ι : Type} [Fintype ι]

variable {x : Dancer ι U X} {y : Dancer ι U Y} {z : Dancer ι U Z}

/-- Recital at a chosen corner. -/
structure Recital (y : Dancer ι U Y) (Q : Aperture ι) (v : ι → ℝ) where
  J : Type
  V : UFrame J
  w : J → Tap Y
  rank (j) : ∀ᶠ i in U.f, (g i).c.rank (w j i).carrier = 1
  upper {X Z : Wire g} {x : Dancer ι U X} {z : Dancer ι U Z} {f m} (b : Beat Q f x y z m)
    {s t} (hs : IsCompact s) (ht : IsOpen t) (h : ∀ y ∈ s, y + v ∈ t) :
    ∀ᶠ j in V.f, cash U m (w j) (x.key s) f (z.key t) = 0
  lower {X Z : Wire g} {x : Dancer ι U X} {z : Dancer ι U Z} {f m} (b : Beat Q f x y z m)
    {p a} (ha : 0 < a) (hp : Q.packet p a ⊆ interior x.panel.region)
    {t} (ht : IsOpen t) (h : ∀ y ∈ Q.packet p a, y + v ∈ t) {e : ℝ} (he : 0 < e) :
    ∀ᶠ j in V.f,
      ENNReal.ofReal (x.panel.u * volume.real (Q.packet p a) * (1 - e)) ≤
        cash U m (w j) (x.key univ) f (z.key tᶜ)

private lemma trim {s} (hs : MeasurableSet s) (F : Finset (Cut Y)) :
    ∃ a, y.Plays s a ∧ ∀ h ∈ F, y.frame.v.stamp h ≤ y.panel.mask sᶜ → a ≤ h := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨_, y.plays_key hs, by simp⟩
  | @insert c _ _ ih =>
    obtain ⟨a, ha, H⟩ := ih
    by_cases hc : y.frame.v.stamp c ≤ y.panel.mask sᶜ
    · refine ⟨a ⊓ c, ⟨hs, ?_⟩, fun h hi hh => ?_⟩
      · rw [Voice.stamp_inf, ha.sings, sup_eq_left.mpr hc]
      · rcases Finset.mem_insert.mp hi with rfl|hi
        · exact inf_le_right
        · exact inf_le_left.trans (H _ hi hh)
    · refine ⟨a, ha, fun h hi hh => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl|hi
      · contradiction
      · exact H _ hi hh



theorem exists_recital [SemiRotorKit.{0,0}]
    (on : ∀ᶠ i in U.f, (g i).On) (Q : Aperture ι)
    {v} (hv : v ∈ closure (interior y.panel.region)) :
    Nonempty (Recital y Q v) := by
  obtain ⟨e, _, ep, lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have probe (n : ℕ) : ∃ q r, 0 < r ∧ r < e n ∧ Q.packet q r ⊆ interior y.panel.region ∧
      Q.packet q r ⊆ Metric.ball v (e n) := by
    obtain ⟨q, hq, h⟩ := Metric.mem_closure_iff.mp hv (e n) (ep n)
    obtain ⟨r, ⟨hp, he⟩, ha, hb⟩ := (eventually_mem_set.mpr (Ioo_mem_nhdsGT (ep n))).and
      (((Q.shrinks (isOpen_interior.mem_nhds hq)).and
        (Q.shrinks (Metric.isOpen_ball.mem_nhds (Metric.mem_ball'.mpr h)))).filter_mono
          nhdsWithin_le_nhds) |>.exists
    exact ⟨q, r, hp, he, ha, hb⟩
  choose q r rp re sub near using probe
  have tube {s t} (hs : IsCompact s) (ht : IsOpen t) (h : ∀ y ∈ s, y + v ∈ t) :
      ∀ᶠ n in atTop, s + Q.packet (q n) (r n) ⊆ t := by
    have incl : s ×ˢ {v} ⊆ (fun p => p.1 + p.2) ⁻¹' t := by rintro ⟨a, _⟩ ⟨ha, rfl : _ = v⟩; exact h a ha
    obtain ⟨_, _, _, op, i, j, k⟩ := generalized_tube_lemma hs isCompact_singleton
      (ht.preimage (continuous_fst.add continuous_snd)) incl
    obtain ⟨d, hd, dsub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (j rfl))
    filter_upwards [lim.eventually (gt_mem_nhds hd)] with n hn
    exact add_subset_iff.mpr fun a ha b hb =>
      @k (a,b) ⟨i ha, dsub (Metric.ball_subset_ball hn.le (near n hb))⟩
  choose p hp good using fun n => trim (y:=y) (Q.compact_packet (q n) (r n)).measurableSet
  choose w hw using fun n F => exists_winner on (p n F)
  let V : UFrame ℕ := ⟨Ultrafilter.of atTop⟩
  let W : UFrame (Finset (Cut Y)) := ⟨Ultrafilter.of atTop⟩
  refine ⟨⟨_, V.prod W, fun j => w j.1 j.2, fun j => (hw ..).rank, ?_, ?_⟩⟩
  · intro _ _ x z _ _ b _ _ hs ht h
    refine (V.eventually_prod).mpr ((tube hs ht h).mono ?_ |>.filter_mono (Ultrafilter.of_le _))
    intro n hn
    obtain ⟨d, hd, H⟩ := b.upper (x.plays_key hs.measurableSet)
      (z.plays_key ht.measurableSet) (Q.compact_packet ..).measurableSet hn
    exact ((eventually_ge_atTop {d}).mono fun F i =>
      H _ (good n F d (i (Finset.mem_singleton_self d)) hd) _ (hw n F)).filter_mono
        (Ultrafilter.of_le _)
  · intro _ _ x z _ _ b _ _ ha hpa _ ht h _ he
    obtain ⟨_, hd, H⟩ := b.lower ha hpa (x.plays_key MeasurableSet.univ) ht.measurableSet
      (z.plays_key ht.measurableSet.compl) _ he
    refine (V.eventually_prod).mpr (Eventually.filter_mono (Ultrafilter.of_le atTop) ?_)
    filter_upwards [tube (Q.compact_packet ..) ht h, lim.eventually (gt_mem_nhds hd)] with n hn en
    exact .of_forall fun F => H _ _ (rp n) ((re n).trans en) (sub n) hn _ (hp n F) _ (hw n F)

end Dancer
end OAI.NumberTheory.Langlands.LatticeModifications.Hum
