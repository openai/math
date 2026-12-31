module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wand.Pair.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.Wand.Strays
import OAI.NumberTheory.Langlands.LatticeModifications.BigMicro.Trunc
import OAI.Combinatorics.Langlands.GapSup
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Frac

/-!
# Separation of readings

We compare two ordinary wagers under a clash (a disagreement of
readings on one leg). They face a joint cost: their join must have
high rank relative to salary.

The local mechanism (year) has to be used with saturation and
pricing with the correct order of choices. We choose:

* one badge b where there's a disagreement on a leg,
* one pair k of its workers — our meter — deep enough that
  removing them won't change salary too much,
* high enough tier n so we can saturate with batches (visits),
* low enough height u that meter pricing works on these batches,
* budget C for the visits,
* year large enough, in particular such that, even for this
  budget, the pricing error divided by u (i.e. (`spill` times bulk)/u)
  and the wager errors will be small compared to year fare (salary × unit).

`Pair.forecast` on its own shows that full coupons from the two
visits have high rank taken together.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wand

open Supply Filter
open scoped _root_.Topology

variable [GenericKit.{0}] [VelocityKit.{0}] {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}

variable {o : Outpost B} {I : Type}

/-- Ability to saturate with affordable visits, plus the basic bounds on capsules. -/
structure Saturates (S : FieldSetup F) (o : Outpost B) : Prop where
  valid {I : Type} {U : UFrame I} {l : S.Scope o.p} {y}
      (r : Station I l y) {A} (hr : r.Valid U A) (P) :
    (r.capsule (fun _ => o.vox) B.gears P A).Valid U
  sits {I : Type} {U : UFrame I} [U.CI] {l : S.Scope o.p} {y}
      (r : Station I l y) {A} (hr : r.Valid U A) {P}
      (slot : ∃ j, A.slots = {j}) (ord : ∀ j ∈ A.slots, (y j).Ordinary) (live : r.Live U P A)
      {ρ w : ℝ} (pos : 0 < ρ) (le : ρ ≤ 1) (lt : w < r.s0.wage r.x P A) :
    ∀ᶠ n in atTop, ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᶠ C in atTop, ∀ᶠ i in U.f,
      ∃ L, ∃ x : Fin L → r.poses A i,
        Batch r A (r.capsule (fun _ => o.vox) B.gears P A) ρ w n u C i x

namespace Pair

open Combinatorics.Langlands

structure Conflict (p : Pair S o I) : Prop where
  valid (j : Bool) : (p.row j).Valid p.U p.A
  badge : p.b ∈ p.A
  clash : ∃ e, Hive.Clash p.l (p.y p.b.slot) (p.side p.b.col) e (p.colors p.b.col)
  slot : ∃ i, p.A.slots = {i}
  ord : ∀ i ∈ p.A.slots, (p.y i).Ordinary

variable {p : Pair S o I} {f : Fleet B.rates o.p}

lemma Visit.Affordable.error {i n j} {v : p.Visit j i} {C δ : ℝ}
    (h : v.Affordable n C) (hc : 0 < C) (pos : 0 < δ) (w : 0 < p.salary)
    (cost : Fin v.L → ℝ)
    (low : ∀ a, cost a ≤ (δ * p.salary / C) * p.mass i) :
    ∑ a, cost a ≤ δ * p.fare i := by
  calc
    _ ≤ ∑ _a : Fin v.L, (δ * p.salary / C) * p.mass i := Finset.sum_le_sum fun a _ => low a
    _ = (δ * p.salary / C) * (v.L * p.mass i) := by simp; ring
    _ ≤ (δ * p.salary / C) * (C * p.unit i) :=
      mul_le_mul_of_nonneg_left h.2 (by positivity)
    _ = _ := by rw [fare, ← mul_assoc, div_mul_cancel₀ _ hc.ne', mul_assoc]

namespace Conflict

variable (h : p.Conflict)
include h

omit [VelocityKit] in
lemma salary_pos : 0 < p.salary :=
  wage_pos (h.valid true) ((p.row true).live_top _ _)

lemma fare_pos (i) : 0 < p.fare i :=
  mul_pos h.salary_pos ((p.cap _ _).unit_pos _)

omit [VelocityKit] in
lemma big : BigMicro p.U p.m := (h.valid true).flight.big _ h.badge

lemma scales (k) : ∀ᶠ i in p.U.f, p.Scales k i := by
  filter_upwards [h.big.trunc.eventually (eventually_gt_atTop k)] with i hi
  obtain ⟨m, u⟩ := omit_scale (p.row true) (fun _ => o.vox) B.gears h.badge
    (i := i) (k := k) hi
  exact ⟨m, u⟩

lemma visits (sat : Saturates S o) (j : Bool) :
    ∀ᶠ k in atTop, ∀ᶠ n in atTop, ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᶠ C in atTop, ∀ᶠ i in p.U.f,
      ∃ v : p.Visit j i, v.Packs k n u C := by
  have := h.big.ci
  have lt : 0.99 * p.salary < p.salary := by linarith [h.salary_pos]
  have lim := omit_wage p.sched Badge.chip p.A p.b
  filter_upwards [lim.eventually (lt_mem_nhds lt)] with k hk
  have cheap : 0.99 * p.salary < p.sched.wage Badge.chip (p.plan k j) p.A := by
    cases j
    · exact lt
    · exact hk
  have live : (p.row j).Live p.U (p.plan k j) p.A := by
    cases j
    · exact (p.row false).live_top _ _
    · exact omit_live (p.row true) p.U p.b k p.A
  have both : 0 < ratio j ∧ ratio j ≤ 1 := by cases j <;> norm_num [ratio]
  filter_upwards [sat.sits _ (h.valid j) h.slot h.ord live both.1 both.2 cheap] with n hn
  filter_upwards [hn] with u hu
  filter_upwards [hu] with C hc
  filter_upwards [hc] with i hi
  obtain ⟨L, x, hx⟩ := hi
  exact ⟨⟨L, x⟩, hx⟩

omit [VelocityKit] in
lemma paid (fee : Hive.Fee f S) (k n) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᶠ i in p.U.f, p.Paid f k n u i := by
  have t : Tendsto p.m p.U.f (comap Micro.M atTop) := tendsto_comap_iff.mpr h.big
  obtain ⟨_, clash⟩ := h.clash
  obtain ⟨δ, pos, bound⟩ := fee clash (S.levels.isCompact n) n _ (gauge_pos n)
    _ (gauge_pos n) k p.b.chip
  filter_upwards [Ioo_mem_nhdsGT pos] with u hu
  filter_upwards [t.eventually bound] with i hi
  exact hi u hu

open Rates

omit [VelocityKit] in
lemma super_small : Tendsto (fun i => super (p.m i)) p.U.f (𝓝 0) := by
  unfold super pot
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.001)).comp h.big))

lemma low_spill (sat : Saturates S o) (k n) {C u} (hc : 0 < C) (hu : 0 < u) (j) :
    ∀ᶠ i in p.U.f, ∀ v : p.Visit j i, v.Affordable n C →
        p.spill u i * v.bulk k ≤ 0.01 * u * p.fare i := by
  let d := p.cap (p.rest k) j
  have valid : d.Valid p.U := sat.valid _ (h.valid j) _
  obtain ⟨K, high⟩ := valid.cut_le
  have lim : Tendsto (fun i => super (p.m i) * (2 * u) * K) p.U.f (𝓝 0) := by
    simpa only [zero_mul] using (h.super_small.mul_const (2 * u)).mul_const K
  have pos := h.salary_pos
  have small := lim.eventually (ge_mem_nhds
    (show 0 < 0.01 * u * p.salary / C from by positivity))
  filter_upwards [h.scales k, high, small] with i scale big low
  have nn : 0 ≤ p.spill u i := by
    have := super_pos (p.m i)
    unfold spill Pair.scale
    positivity
  intro v hv
  rw [Visit.bulk, Finset.mul_sum]
  apply hv.error hc (by positivity) pos
  intro a
  calc
    _ ≤ p.spill u i * (K * d.mass i) := mul_le_mul_of_nonneg_left (big _) nn
    _ = super (p.m i) * (2 * u) * K * p.mass i := by
      rw [show p.mass i = p.scale i * d.mass i from scale.mass, spill]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right low ((p.cap ⊤ true).mass_pos _).le

end Conflict

theorem forecast (h : p.Conflict) (sat : Saturates S o)
    (has : f.has o.vox) (vessel : Vessel) (fee : Hive.Fee f S) :
    ∃ n, ∃ C > 0, ∀ᶠ i in p.U.f,
      ∃ v : ∀ j, p.Visit j i,
        (∀ j, (v j).Affordable n C) ∧
        1.4 * p.fare i ≤ rk ((v true).group ⊔ (v false).group) := by
  obtain ⟨k, x, y⟩ := ((h.visits sat true).and (h.visits sat false)).exists
  obtain ⟨n, x, y⟩ := (x.and y).exists
  have pos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
  obtain ⟨u, hu, paid, x, y⟩ := (pos.and ((h.paid fee k n).and (x.and y))).exists
  obtain ⟨C, hc, x, y⟩ := ((eventually_gt_atTop 0).and (x.and y)).exists
  refine ⟨n, C, hc, ?_⟩
  filter_upwards [x, y, paid, h.scales k,
    eventually_all.mpr (h.low_spill sat k n hc hu)] with i xv yv money s low
  have both (j : Bool) : ∃ v : p.Visit j i, v.Packs k n u C := by cases j <;> assumption
  choose v hv using both
  have afford (j) := (hv j).affordable s
  refine ⟨v, afford, ?_⟩
  exact high_rank vessel has h.badge hu (h.fare_pos i).le hv s money
    fun j => low j _ (afford j)

abbrev Pass (p : Pair S o I) (j : Bool) (m : ∀ i, p.Cuts i) :=
  Tender.Pass (Tender.actual o (fun _ => p.t j)) p.U p.A p.z m

lemma Pass.covers (h : p.Conflict) {j} {m : ∀ i, p.Cuts i}
    (pass : p.Pass j m) (n) {C δ} (hc : 0 < C) (pos : 0 < δ) :
    ∀ᶠ i in p.U.f, ∀ v : p.Visit j i, v.Affordable n C →
      gap v.group (m i) ≤ δ * p.fare i := by
  have prize := (Terrain.pass_iff o (h.valid j) m).mp pass
  have w := h.salary_pos
  filter_upwards [prize.hits n (δ * p.salary / C) (by positivity)] with i hit
  intro v hv
  refine (gap_sup_left _ v.full _).trans (hv.error hc pos w _ ?_)
  intro a
  exact hit _ ⟨_, hv.1 a, rfl⟩

omit [VelocityKit] in
lemma salary_eq (p : Pair S o I) : p.salary = p.sched.harvest p.A := by
  have dab (A) : p.sched.dab Badge.chip ⊤ A = p.sched.pigment A := by
    simp [Schedule.dab, Badge.chip, WorkerSet.width_top, Schedule.pigment]
  have norm : p.sched.sigma p.A = 1 := by
    simp [Schedule.sigma, Schedule.weight, Schedule.vol]
  unfold salary Schedule.wage Schedule.harvest
  rw [norm, one_mul]
  apply Finset.prod_congr rfl
  intro j _
  rw [dab, Schedule.yield_pigment]
  rfl

theorem apart (h : p.Conflict) (sat : Saturates S o)
    (has : f.has o.vox) (vessel : Vessel) (fee : Hive.Fee f S)
    {m m' : ∀ i, p.Cuts i} (pass : p.Pass true m) (pass' : p.Pass false m') :
    ∀ᶠ i in p.U.f,
      1.3 * rent o (p.t true) p.A (p.z i) ≤ rk (m i ⊔ m' i) := by
  obtain ⟨n, C, hc, years⟩ := forecast h sat has vessel fee
  have pos : (0 : ℝ) < 0.05 := by norm_num
  filter_upwards [years, pass.covers h n hc pos, pass'.covers h n hc pos] with i both x y
  obtain ⟨v, hv, big⟩ := both
  have g := (sub_rk_le_gap _ _).trans ((gap_sup₂ _ _ _ _).trans
    (add_le_add (x _ (hv true)) (y _ (hv false))))
  have eq : rent o (p.t true) p.A (p.z i) = p.fare i := by
    rw [fare, salary_eq, rent]
    congr 1
    exact (Terrain.prize_unit o (fun _ => p.t true) (p.t true) p.z p.A i).symm
  rw [eq]
  linarith only [g, big]

end Pair

theorem separate {f : Fleet B.rates o.p} (sat : Saturates S o)
    (has : f.has o.vox) (vessel : Vessel) (fee : Hive.Fee f S) : Strays S o := by
  rintro l l' y ⟨colors, side, venue⟩ ⟨colors', side', venue'⟩ I U g A z
    legal legal' split split' eq sideEq rate j hj ord e diff m m' pass pass'
  change colors = colors' at eq
  change side = side' at sideEq
  subst colors' side'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
  let p : Pair S o I :=
    ⟨fun j => cond j l l', y, colors, side, Bool.rec venue' venue, U, A, z, b⟩
  suffices h : p.Conflict from Pair.apart h sat has vessel fee (m := m) (m' := m') pass pass'
  have valid (i : Bool) : (p.row i).Valid p.U p.A := by
    have ok : (p.t i).Legal g := by
      cases i
      · exact legal'
      · exact legal
    exact (ok.climate (.of_forall fun _ => rfl)).valid rate.toOn
  obtain ⟨j, slot⟩ := Finset.card_eq_one.mp rate.single
  refine ⟨valid, hb, ⟨e, ?_, diff, (valid true).strict b hb⟩, ⟨_, slot⟩, ?_⟩
  · rintro (_ | _)
    · exact split'
    · exact split
  · intro k hk
    change k ∈ A.slots at hk
    rw [slot, Finset.mem_singleton] at hk hj
    rw [hk, ← hj]
    exact ord

end OAI.NumberTheory.Langlands.LatticeModifications.Wand
