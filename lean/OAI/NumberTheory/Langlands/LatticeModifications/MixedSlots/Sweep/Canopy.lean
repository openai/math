module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep.Motor.Move
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep.Sheaf

/-!
# Arc test and synchronized sensor

Result: `Potable` gives `Sensors`. This closes (up to kit/API inputs)
the tour-to-camp side of the sweeps for force:tail (mixed slots).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep

open AlgebraicGeometry.Langlands

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Gale

variable {a : Trial w} {i : a.I} {L : Lineup a i}
  {c : Tune w} {rain : a.Pose i → ℝ}

namespace Motor

variable (g : Motor L c rain)

def Plays (X : Sheet p) (y : X.Pt → a.Pose i) (s : ∀ n, X.Pt → Seats L n) :=
  ∀ b, (g.engine b).Plays X (y · b) (fun n z => s n z b)

open _root_.Topology BLine
open scoped Berk

/-- Using the joint potential (at fixed periods) and `Engine.Plays` in each
block, get the PSH test on a sheet. Use local constancy of input periods and
block motion data; joint motions are simultaneous motions on the blocks. -/
lemma sheaf (X : Sheet p) {y s} (h : g.Plays X y s) :
    Sheaf X (fun z => g.part (y z)) (fun P n z => g.value P (s n z)) := by
  have fits : ∀ᶠ n in atTop, ∀ z, g.Fits (y z) (s n z) := by
    filter_upwards [eventually_all.mpr fun b => (h b).fits] with n hn
    exact fun z b => hn b z
  have good (P) : ∀ᶠ n in atTop, ∀ z, g.part (y z) = P →
      L.Good (g.decks n P) c.H c.C (s n z) := by
    filter_upwards [fits] with n hn z hz
    subst P
    exact (hn z).good
  constructor
  · intro a
    choose P hP using fun b => (h b).part a
    refine ⟨P, ?_⟩
    filter_upwards [eventually_all.mpr hP] with z hz
    exact funext hz
  · exact ⟨_, fits.mono fun _ hn z => (hn z).bound⟩
  · intro P z hz
    have same : ∀ᶠ (x : ℕ × X.Pt) in atTop ×ˢ 𝓝 z,
        L.Same (g.decks x.1 P) (s x.1 x.2) (s x.1 z) := by
      refine eventually_all.mpr fun b => eventually_all.mpr fun j => eventually_all.mpr fun r => ?_
      obtain ⟨U, hU, u⟩ := ((h b).drift j r).uniform z
      filter_upwards [tendsto_fst.eventually u, tendsto_snd.eventually (eventually_mem_set.mpr hU)]
        with x h₁ h₂
      exact h₁ _ h₂
    filter_upwards [tendsto_fst.eventually (good P), same] with x hg hs hx
    exact (g.cert _ P).same (hg _ hx) (hg _ hz) hs
  · intro q ha V o sub pull reg P hp
    have h₁ := eventually_all.mpr fun b => eventually_all.mpr fun j => eventually_all.mpr fun r =>
      ((h b).drift j r).arc q o sub pull reg (Λ := P b j r)
        (fun t ht => congrFun (congrFun (congrFun (hp t ht) b) j) r)
    filter_upwards [good P, h₁] with n hg hm
    exact (g.cert n P).motion ha o sub _
      (fun b j => ⟨fun r => (hm b j r).1, fun r => (hm b j r).2⟩)
      (fun _ ht => hg _ (hp _ ht))

abbrev plain (n) (y : a.Pose i) : Seats L n :=
  fun b => (g.engine b).plain n (y b)

lemma plain_corr {y} (hy : Allows a c.N y) :
    ∀ᶠ n in atTop, L.corr (g.fromPose n y) (g.plain n y) = 0 := by
  have h := eventually_all.mpr fun b => eventually_all.mpr fun j => eventually_all.mpr fun r =>
    ((g.engine b).method j r).plain_good _
      ((g.engine b).geom.bounded _ (hy b) j r)
  filter_upwards [h] with n hn
  exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun r _ =>
    mul_eq_zero_of_right _ (sub_eq_zero.mpr (hn b j r).2)

abbrev canopy (t : Tent a i) (n) (y : a.Pose i) : Seats L n :=
  fun b => (g.engine b).canopy n (t.camp b) (t.lift b (y b))

variable {t : Tent a i} (ht : t.Good c.P c.N)
include g ht

lemma canopy_move {y} (hy : Allows a c.N y) :
    ∀ᶠ n in atTop, g.Move y c.P (t.volt y) (g.plain n y) (g.canopy t n y) := by
  have h := eventually_all.mpr fun b =>
    (g.engine b).canopy_move (ht b) (d := t.lift b (y b)) (by rw [t.through]; exact hy b)
  filter_upwards [h] with n hn
  exact ⟨fun b => by simpa only [t.through] using hn b,
    fun b => (g.tracks b).volt (c.pos.le.trans c.enough) (ht b) _⟩

/-- Use accent trace from each engine. This creates synchronized arc seats
with synchronized moves from canopy seats. -/
lemma trace (X : Sheet p) {r} (hr : r ∈ Set.Icc 0 c.P) {y ξ}
    (ha : t.Accent X c.P r c.N y ξ) (hy : ∀ z, Allows a c.N (y z)) :
    ∃ s, g.Plays X y s ∧ ∀ z, ∀ᶠ n in atTop,
      g.Move (y z) r (ξ z) (g.canopy t n (y z)) (s n z) := by
  choose s pl mv using fun b =>
    (g.engine b).trace (ht b) hr X (ha b) (fun z => by rw [t.through]; exact hy z b)
  refine ⟨fun n z b => s b n z, fun b => ?_, fun z => ?_⟩
  · simpa only [Function.comp_def, t.through] using pl b
  · filter_upwards [eventually_all.mpr fun b => mv b z] with n hn
    exact ⟨fun b => by simpa only [t.through] using hn b,
      fun b => (g.tracks b).trace hr.1 (ht b) X (ha b) z⟩

/-- Sweep on tent from the motor; potential limit at canopy seats.
Estimates: canopy move, arc move prices, PSH test via joint arc sheaf. -/
lemma sensor [Berk.Curves (K p)] {η} (he : c.error L + c.δ ≤ η) :
    Nonempty (t.Sensor c.P c.N η rain) := by
  let u y n := g.value (g.part y) (g.canopy t n y)
  have lim {y} (hy : Allows a c.N y) : Tendsto (u y) ultra (𝓝 (limit (u y))) :=
    tends ((g.canopy_move ht hy).mono fun _ h => h.dst.bound)
  refine ⟨⟨fun y => limit (u y), ?_, ?_⟩⟩
  · intro y hy
    refine le_of_tendsto (((lim hy).add tendsto_const_nhds).sub tendsto_const_nhds).abs
      (Ultrafilter.of_le _ ?_)
    filter_upwards [g.canopy_move ht hy, g.plain_corr hy] with n hm hc
    have h := (g.cert ..).hit hm.src.fits
    rw [hc, add_zero] at h
    have hp := c.pos.le.trans c.enough
    dsimp only [u]
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (hm.price ⟨hp, le_rfl⟩), abs_le.mp h,
      mul_le_mul_of_nonneg_left c.enough c.delta.le, mul_le_mul_of_nonneg_right he hp]
  · intro X r hr y ξ ha hy
    obtain ⟨s, pl, mv⟩ := g.trace ht X hr ha hy
    refine (g.sheaf X pl).aw _ (fun z => ?_)
      (fun z => (lim (hy z)).sub tendsto_const_nhds)
    have h : c.error L ≤ η := by linarith only [he, c.delta]
    filter_upwards [mv z] with n hn using
      (hn.price hr).trans (mul_le_mul_of_nonneg_right h hr.1)

end Motor

theorem Potable.sensors [RowAPI] [MeterAPI] [Berk.Curves (K p)]
    [GenericKit.{0}] {k : LabelKit} {R : RateAtlas k} {f : Fleet R p}
    {x : Audition a f} (h : Potable x) : Sensors x := by
  intro H P N hp hP η he α ha
  filter_upwards [h.motor H P N hp hP η he α ha] with i hi T t ht
  obtain ⟨_, _, rfl, rfl, hc, ⟨g⟩⟩ := hi T
  exact g.sensor ht hc

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep
