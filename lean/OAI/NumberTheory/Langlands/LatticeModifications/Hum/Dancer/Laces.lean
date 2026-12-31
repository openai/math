module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Dancer.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Stripe
public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Tickets
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Gap
import OAI.NumberTheory.Langlands.LatticeModifications.SaleBook

/-!
# Materializing corners
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hum
open Filter Mirror
open scoped Ac ENNReal

open Crystal MeasureTheory Set
open scoped Pointwise Topology


open Strings Supply

namespace Dancer

variable {I : Type} {g : I → Gear} {U : UFrame I}
  {X Y Z : Wire g} {ι : Type} [Fintype ι]

variable (x : Dancer ι U X)

/-- Play a corner band. -/
structure Band (S : Set (ι → ℝ)) (a : ∀ i, Kiln.Band (g i).g (X i)) : Prop where
  base : x.Plays ∅ (fun i => (a i).base)
  cut : x.Plays S (fun i => (a i).cut)

structure Rail (S : Set (ι → ℝ)) (G : Tuning)
    (a : ∀ i, Stair (g i).g Badges (X i)) : Prop
    extends x.Band S (fun i => (a i).toBand) where
  strip (k) : x.Plays (stripe S x.panel.B (G.debt k)) (fun i => (a i).stripe k)
  fair (i) : (a i).Fair G

structure Gate (S : Set (ι → ℝ)) (G : Finset Badges → ℕ → ℝ)
    (a : ∀ i, Strings.Shutter (g i).g Badges (X i)) : Prop
    extends x.Band univ (fun i => (a i).toBand) where
  off : x.Plays Sᶜ (fun i => (a i).off)
  targetK (U k) : x.Plays (target S (G U k)) (fun i => (a i).win U k)

variable {x} {S T : Set (ι → ℝ)} {a c : Cut X} {G : Tuning}

lemma Rail.last {r} (h : x.Rail S G r) (k) :
    x.Band (stripe S x.panel.B (G.debt k)) (fun i => (r i).level k) :=
  ⟨h.base, h.strip k⟩


lemma Plays.sings_empty (ha : x.Plays ∅ a) : x.frame.v.stamp a = x.panel.hi := by
  rw [ha.sings, compl_empty]; rfl

lemma Plays.sings_all (ha : x.Plays univ a) : x.frame.v.stamp a = x.panel.lo := by
  rw [ha.sings, compl_univ]; rfl

lemma Plays.order (ha : x.Plays S a) (hc : x.Plays T c) (h : S ⊆ T) :
    x.frame.v.stamp c ≤ x.frame.v.stamp a := by
  rw [ha.sings, hc.sings]
  exact x.panel.mono hc.meas.compl ha.meas.compl (compl_subset_compl.mpr h)

lemma Plays.up (ha : x.Plays S a) (h : x.frame.v.stamp a ≤ x.frame.v.stamp c) :
    x.Plays S (c ⊔ a) :=
  ⟨ha.meas, by rw [Voice.stamp_sup, inf_eq_right.mpr h]; exact ha.sings⟩

lemma Plays.down (ha : x.Plays S a) (h : x.frame.v.stamp c ≤ x.frame.v.stamp a) :
    x.Plays S (a ⊓ c) :=
  ⟨ha.meas, by rw [Voice.stamp_inf, sup_eq_left.mpr h]; exact ha.sings⟩


lemma band (x : Dancer ι U X) (hs : MeasurableSet S) : ∃ a, x.Band S a := by
  obtain ⟨p, hp⟩ := x.exists_plays MeasurableSet.empty
  obtain ⟨q, hq⟩ := x.exists_plays hs
  exact ⟨fun i => ⟨p i, p i ⊔ q i, le_sup_left⟩, hp,
    hq.up (hp.order hq (empty_subset S))⟩


lemma rail (x : Dancer ι U X) (hs : MeasurableSet S) (G : Tuning) : ∃ a, x.Rail S G a := by
  obtain ⟨a, ha⟩ := x.band hs
  let p : Cut X := fun i => (a i).base
  let q : Cut X := fun i => (a i).cut
  have le : p ≤ q := fun i => (a i).le
  have step (n) : ∃ d, x.Plays (stripe S x.panel.B n) d ∧ p ≤ d ∧ d ≤ q ∧ (n = 0 → d = p) := by
    by_cases hn : n = 0
    · rw [hn, stripe_zero]
      exact ⟨p, ha.base, le_rfl, le, fun _ => rfl⟩
    obtain ⟨c, hc⟩ := x.exists_plays (stripe_meas (B := x.panel.B) (D := n) hs)
    have h := hc.down (hc.order ha.cut stripe_sub)
    exact ⟨p ⊔ c ⊓ q, h.up (ha.base.order h (empty_subset _)),
      le_sup_left, sup_le le inf_le_right, fun e => (hn e).elim⟩
  choose d hd lo hi zero using step
  refine ⟨fun i => ⟨a i, fun k => d (G.debt k) i, fun k => lo _ i, fun k => hi _ i,
    congrFun (zero _ (by simp [Tuning.debt])) i⟩, ha, fun k => hd _, ?_⟩
  exact fun i _ _ e => congrFun (congrArg d e) i


lemma Rolls.gate {s t} (h : x.Rolls s t) (hs : MeasurableSet S)
    (G : Finset Badges → ℕ → ℝ) :
    ∃ a, x.Gate S G a ∧ ∀ i, (a i).toScreen.Roll (s i) (t i) := by
  obtain ⟨a, ha⟩ := x.band MeasurableSet.univ
  let p : Cut X := fun i => (a i).base
  let q : Cut X := fun i => (g i).g.floor (s i) (X i) ⊔ (a i).cut
  have le : p ≤ q := fun i => (a i).le.trans le_sup_right
  have hq : x.Plays univ q := ha.cut.up (ha.cut.sings_all.le.trans h.late)
  let b : Cut X := fun i => (tau (t i) _).push (q i)
  have hp : x.Plays ∅ (b ⊔ p) := by
    refine ha.base.up (x.edge_zero.mp ?_)
    let d : Cut X := fun i => (g i).g.back (t i) (p i)
    have : edge U x.m q d = 0 :=
      x.edge_zero.mpr ((h.next p ha.base.sings_empty).trans hq.sings_all.ge)
    exact (gain_congr _ (.of_forall fun _ => Mor.gap_gc ..)).trans this

  obtain ⟨w, hw⟩ := x.exists_plays hs.compl
  let d := b ⊔ p ⊔ w
  have hd : x.Plays Sᶜ d := hw.up (hp.order hw (empty_subset _))
  refine ⟨fun i => ⟨⟨⟨(b ⊔ p) i, q i, sup_le (push_tau_le ..) (le i)⟩, d i,
    fun _ => d i, le_sup_left, fun _ => le_rfl⟩,
    fun U k => d i ⊔ x.key (target S (G U k)) i,
    fun _ _ => le_sup_left⟩, ⟨⟨hp, hq⟩, hd, ?_⟩, fun _ => ⟨le_sup_left, le_sup_left⟩⟩
  intro U k
  exact (x.plays_key (target_meas hs)).up (hd.order (x.plays_key (target_meas hs)) off_sub)


variable {m : I → ℝ}

lemma Band.span {d} (h : x.Band S d) (hm : m =ᶠ[U.f] x.m) (pos : ∀ᶠ i in U.f, 0 < m i)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in U.f, m i * (x.panel.size S - e) ≤ (d i).span := by
  let a := fun i => gap (d i).cut (d i).base
  have eq : gain U m a = ENNReal.ofReal (x.panel.size S) := by
    simpa only [sdiff_empty] using (gain_meter _ hm).trans (h.cut.edge_eq h.base)
  have lim := ENNReal.tendsto_toReal (eq.trans_lt ENNReal.ofReal_lt_top).ne |>.comp
    (gain_tendsto' pos a)
  rw [eq, ENNReal.toReal_ofReal (x.panel.size_nonneg S)] at lim
  filter_upwards [pos, lim.eventually (lt_mem_nhds (sub_lt_self _ he))] with i pi li
  rw [Function.comp_apply, ENNReal.toReal_ofReal (div_nonneg (gap_nonneg ..) pi.le)] at li
  have lb := (lt_div_iff₀' pi).mp li
  exact lb.le.trans_eq (by
    rw [Palet.gap_def, inf_eq_right.mpr (d i).le]
    rfl)


lemma Band.under {d} (h : x.Band S d) (hm : m =ᶠ[U.f] x.m)
    (pos : ∀ᶠ i in U.f, 0 < m i) {e : ℝ} (he : 0 < e)
    {H : Cut X} {p} (mk : x.Marked H p) (sep : Tile ι p ⊆ Sᶜ) :
    ∀ᶠ i in U.f, m i * (x.panel.size S - e) ≤ (d i).spanUnder (H i) := by
  let a : Cut X := fun i => (d i).cut
  have lo : (x.frame.v.stamp H) ⊓ x.panel.hi ≤ x.panel.mask Sᶜ :=
    (inf_le_inf le_sup_right le_rfl).trans
      (mk.trans (x.panel.mono Tile.meas h.cut.meas.compl sep))
  have reg : x.Plays S (a ⊓ H ⊔ fun i => (d i).base) := by
    refine ⟨h.cut.meas, ?_⟩
    rw [Voice.stamp_sup, Voice.stamp_inf, h.cut.sings, h.base.sings_empty,
      sup_inf_assoc_of_le _ (x.panel.le_hi h.cut.meas.compl), sup_eq_left.mpr lo]
  exact Band.span (d := fun i => ⟨_, _ , le_sup_right⟩) ⟨h.base, reg⟩ hm pos he

end Dancer
end OAI.NumberTheory.Langlands.LatticeModifications.Hum
