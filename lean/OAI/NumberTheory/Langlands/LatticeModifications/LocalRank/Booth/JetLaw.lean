module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Booth
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Bouquet.Sheltered
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesRadio
import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Desk.Capture

/-!
# Jet law

Construct the evidence for K. For cofinality, use Radio for
countability of tests, and capture the resulting families.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Booth

open Filter PressureRoots
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I} {r : Station I l y}
    {A : Badges} {b : Bouquet r}
    [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
    [Serre.Available.{0}] {Ω : Type} [MeasurableSpace Ω]
    (g : Booth r U A f Ω) {c d : Bouquet.Price r A}

attribute [local instance] prob

private lemma mark {e : I → Ω} {s} (hs : (g.book e).writes s) {n}
    (hn : ∀ᶠ x in U.sites (r.poses A), x ∈ s → x ∈ g.prog.tier n) :
    ∃ a : g.arrays, ∀ᶠ x in U.sites (r.poses A), x ∈ s → x.2 ∈ a.val x.1 := by
  obtain ⟨a,ha,h⟩ := Capsule.exists_roll (g.valid e) g.v
    (Set.inter_subset_right (s := s) (t := g.prog.tier n))
    (hs.subset Set.inter_subset_left)
  refine ⟨⟨a,g.relay.arrays.ge ha⟩, ?_⟩
  filter_upwards [hn,h] with x ht hx h
  exact hx.mpr ⟨h, ht h⟩

variable [U.CI] (radio : Fleet.Radio.{0} f l)
include radio

private lemma probes (hd : Cheap U d)
    {b : Stand r.v A.slots} (good : b.Good U r.v0.tariff)
    (staff : b.Staffed r A U) {z} (hz : z ∈ Crystal.wing b.cone)
    {n h} (hd' : b.area ≠ 0 → ∀ᶠ x in U.sites (r.poses A), x ∈ b.jobs r A g.v.width z →
      x ∈ g.prog.tier n ∧ h ≤ d x) :
    ∃ s : Set g.arrays, s.Countable ∧
      ∀ e p, (∀ a ∈ s, g.take e d a ≤ p) →
        b.ask r A g.v (g.book e).surface z h ≤ p := by
  by_cases zero : b.area = 0
  · refine ⟨∅,Set.countable_empty,?_⟩
    intro e p _
    let w := max h 0
    have cost := (g.upper e _ good staff).cost hz h w (le_max_right ..)
    rw [zero,mul_zero,zero_mul,mul_zero,gap_nonpos,
      Stand.ask_nonpos _ (sub_nonpos.mpr (le_max_left ..))] at cost
    exact cost.trans bot_le
  specialize hd' zero
  obtain ⟨tests,count,sub,tx⟩ := radio ⊤ (v := g.v)
    ⟨1,zero_lt_one,.of_forall fun i => (g.width i).ge⟩ g.rv good staff hz h
  have air (e) : (g.book e).Broadcasts (b.jobs r A g.v.width z) h tests :=
    tx (fun i => (g.seat (e i)).D) (fun _ => Fleet.Single.has _) (g.valid e)
  obtain ⟨e₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure g.test.prob
  choose a marked using fun t : tests =>
    g.mark ((air (fun _ => e₀)).writes _ t.2) (n := n) (hd'.mono
      (fun _ hx h => (hx (sub _ t.2 h)).1))
  have := count.to_subtype
  refine ⟨Set.range a, Set.countable_range _, ?_⟩
  intro e p le
  refine ((g.upper e b good staff).forms hz h).le
    (OrderSheet.Clear.covers ((air e).hears p ?_))
  intro t ht
  refine le_trans ?_ (le _ (Set.mem_range_self (⟨t,ht⟩ : tests)))
  refine OrderSheet.Files.take_mono
    ((g.book e).files_tab ((air e).writes t ht) h) (g.files hd _ _) ?_
  filter_upwards [hd',marked ⟨t,ht⟩] with x hx ha
  by_cases hm : x ∈ t
  · simp [hm,rollTab,ha hm,(hx (sub t ht hm)).2]
  simp [hm]

variable {st j j' w : ℝ} {times : Finset ℝ}

omit [U.CI] radio in
private lemma bid_rollTab (hf : (b.ray A).Bid U st j times c) (a : g.arrays) :
    (b.ray A).Bid U st j times (rollTab c a.val) := by
  filter_upwards [hf] with x hx
  by_cases ha : x.2 ∈ a.val x.1
  · simpa [rollTab,ha]
  simp [rollTab,ha]

variable (hb : b.Ready U A) (shelter : b.Sheltered U A g.bank)
include hb

omit radio in
private lemma upper_cost (hs : b.Start A st) (hj : 0 < j)
    (hc : (b.ray A).Within U st j c) (hw : 0 ≤ w) :
    g.desk.capCost c w ≤ w * b.simplex A j := by
  have := g.ne_top
  obtain ⟨times,ht,hc⟩ := hc
  refine le_of_tendsto (g.desk.meter_change hc.top w) (.of_forall (fun a => ?_))
  refine (g.desk.test_change hc.top hw a).upper g.read ?_
  intro e
  have ok := g.files hc.top a e
  have cost := Bouquet.ray_upper hb hs (g.book e) g.v (funext g.width) (g.upper e)
    hj times ht _ ok (g.bid_rollTab hc a) hw
  rw [ok.take_sub hw] at cost
  rw [clip_eq_gap, sup_bot_eq,gap_eq,sup_of_le_left (lower_le ..)]
  exact cost

include shelter

private lemma eventually_le_price (hs : b.Start A st) (hj : j' < j)
    (hc : (b.ray A).Within U st j' c) (hw : 0 < w) (q : ℝ) :
    ∀ᶠ t in atTop, g.desk.capCost c w ≤
      g.desk.capCost ((b.ray A).offer (st+t) false (t*j - q)) w := by
  obtain ⟨times,ht,hc⟩ := hc
  filter_upwards [eventually_gt_atTop 0,
    Bouquet.eventually_cover hb hs hj ht q (funext g.width)] with t ht ep
  obtain ⟨s,z,h,hh,good,sub,cover⟩ := ep
  let d := (b.ray A).offer (st+t) false (t*j - q)
  have hd : Cheap U d := Desk.cheap_offer
  obtain ⟨n,hn⟩ := shelter _ (add_pos_of_nonneg_of_pos hs.1 ht)
  have test (i) (nz : (s i).area ≠ 0) : ∀ᶠ x in U.sites (r.poses A), x ∈ (s i).jobs r A g.v.width z →
      x ∈ g.prog.tier n ∧ h ≤ d x := by
    apply UFrame.eventually_sites.mpr
    filter_upwards [hn] with k hk x hx
    have dom : x ∈ b.domain A (st+t) false k := sub i nz ⟨k,x⟩ hx
    exact ⟨hk x dom, by simp [d,Ray.offer,Bouquet.ray,dom,hh]⟩
  choose t count probes using fun i =>
    g.probes radio hd (good i).1 (good i).2.1 (good i).2.2 (test i)
  refine g.desk.capture (fun _ _ => ⟨_,isClosed_univ.isComplete, fun _ _ => trivial⟩)
    hc.top hd (Set.countable_iUnion count) ?_ hw
  intro a e p le
  refine (cover (g.book e) (fun i => g.upper e _ (good i).1 (good i).2.1)
    _ (g.files hc.top a e) (g.bid_rollTab hc a)).trans ?_
  exact Finset.sup_le (fun i _ => probes i e p (fun a ha => le _ (Set.mem_iUnion.mpr ⟨i,ha⟩)))

lemma jets : (b.ray A).JetLaw U g.P := by
  refine g.desk.jets_of (Bouquet.eventually_start hb).exists ?_ ?_
  · intro _ _ _ hs hj _ hc hw
    exact g.upper_cost hb hs hj hc hw.le
  intro st j j' w hs _ hj c hc hw q L hL
  filter_upwards [g.eventually_le_price radio hb shelter hs hj hc hw q] with t le
  exact hL.trans_le le

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Booth
