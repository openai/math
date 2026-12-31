module

public import OAI.NumberTheory.Langlands.LatticeModifications.Third.AnchorCharts
import OAI.NumberTheory.Langlands.LatticeModifications.Net

/-!
# Boxes after chart change

We check that anchor tiers can indeed be read as compact ranges
of labels and fixed positive-depth boxes in the destination charts.
We compare the two notions at the level of finite covers, as
appropriate for the eventual membership conditions in the definition
of arrays.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Third

open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}

open Tags.String Filter

variable {y : ℕ → S.QuakeShape} {I : Type} (r : Station I l y) (A : Badges) (q : Filter I)

/-- Tags converge by depth; current pairs can be compared
to pairs over the limiting tags. -/
def Matches : Prop :=
  ∀ (z : A.slots) (d : ℝ), ∀ᶠ i in q,
    TagSynch d (r.v0.tag z) ((r.v i).tag z) ∧
    ∀ x : r.poses A i, ∃ x₀ : (r.v0.quake z).Pair,
      ∀ side, Synch d (x₀.string side) ((x.pair z).string side)

namespace AnchorChart

variable {a : S.QuakeShape} {base : TagList l} (g : AnchorChart l a)

abbrev Centers (base : TagList l) := Finset (g.transport.Output base)

/-- Membership in the union of boxes with these centers, after transport.
For the center of the box we use the chart-changed tags at the limit. -/
def inBoxes (d : ℝ) (c : g.Centers base) {t : TagList l} (x : (quake a t).Pair) : Prop :=
  ∃ y, g.transport.via t (x.string g.side) y ∧ ∃ z ∈ c, Synch d z y

lemma boxes_fits (h : g.transport.Law base)
    {d : ℝ} (hd : 0 < d) (c : g.Centers base) :
    ∀ᶠ n in atTop, ∀ {t : TagList l} (x : (quake a t).Pair),
      g.inBoxes d c x → g.fits n x ∧ ∀ s, (x.string s).Bounded n := by
  -- We bound and anchor using the finitely many chosen centers.
  have ef : ∀ᶠ m : ℕ in atTop, ∀ z ∈ c, z.Bounded m ∧ z.Anchored d m := by
    have := Scope.tilt_separable p
    apply c.eventually_all.mpr
    intro z _
    obtain ⟨j, hj⟩ := z.exists_bounded
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop j),
      z.often_anchor d] with _ h1 h2
    exact ⟨hj.weaken h1, h2⟩
  obtain ⟨m, hm⟩ := ef.exists
  obtain ⟨m', hb⟩ := h.bound m
  have ht : Tendsto δ atTop (nhds 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop m',
    ht.eventually (ge_mem_nhds hd)] with n le le' lt
  rintro t x ⟨y, hy, z, hz, sync⟩
  have b := (sync.bounded_iff hd).mp (hm z hz).1
  have a := sync.anchor_iff.mp (hm z hz).2
  refine ⟨⟨y, hy, b.weaken (by exact_mod_cast le), a.mono lt le⟩, fun s => ?_⟩
  exact (pair_bound x g.side s).mp ((hb hy b).weaken (by exact_mod_cast le'))

end AnchorChart

variable {r A q}

lemma AnchorChart.limiting_centers (hm : Matches r A q)
    (z : A.slots) (g : AnchorChart l (y z)) (h : g.transport.Law (r.v0.tag z)) (n : ℕ) :
    ∃ c : g.Centers (r.v0.tag z), ∀ᶠ i in q, ∀ x : r.poses A i,
      g.fits n (x.pair z) → g.inBoxes (δ n) c (x.pair z) := by
  obtain ⟨c, -, cover⟩ :=
    anchor_net (fun x : g.transport.Output (r.v0.tag z) => x) (δ n) n
  use c
  obtain ⟨e, -, depth⟩ := h.depth (δ n) (δ_pos n)
  filter_upwards [hm z e] with i hi x
  rintro ⟨w, via, -, anchored⟩
  -- Match w with an output at the limiting tags; use the covering there.
  obtain ⟨x₀, close⟩ := hi.2 x
  obtain ⟨w₀, via₀⟩ := (depth (.refl _)).2.1 (x₀.string g.side)
  have sync := (depth hi.1).2.2 via₀ via (close g.side)
  obtain ⟨b, hb, eb⟩ := cover w₀ (sync.anchor_iff.mpr anchored)
  exact ⟨w, via, b, hb, eb.symm.trans sync⟩

namespace AnchorCharts

/-- Finitely many of the anchor chart choices and finitely many
centers per chart, using one positive depth throughout. -/
structure Boxes (P : AnchorCharts l y A) (v : Venue l y) where
  depth : ℝ
  pos : 0 < depth
  count : ℕ
  centers (z : A.slots) (k : Fin count) : (P.chart z k).Centers (v.tag z)

variable {P : AnchorCharts l y A} {v : Venue l y}

def Boxes.Covers (B : P.Boxes v) {v' : Venue l y} (x : v'.Pose A.slots) : Prop :=
  ∀ z, ∃ k : Fin B.count, (P.chart z k).inBoxes B.depth (B.centers z k) (x.pair z)

/-- For each tier, we can fix finite lists of centers (strings at
limiting tags). Eventually each eligible pose anchors, in each slot,
in one of the specified boxes in one of the specified destination
charts. Label compactness is already part of tier membership. -/
theorem limiting_centers (hm : Matches r A q) (h : P.Valid r.v0) (n : ℕ) :
    ∃ B : P.Boxes r.v0, ∀ᶠ i in q, ∀ x, ⟨i, x⟩ ∈ P.tier r n → B.Covers x := by
  choose c hc using fun z (k : Fin (n+1)) =>
    (P.chart z k).limiting_centers hm z (h z k) n
  refine ⟨⟨_, δ_pos n, _, c⟩, ?_⟩
  filter_upwards [eventually_all.mpr fun z => eventually_all.mpr (hc z)] with i hi x hx z
  obtain ⟨k, le, f⟩ := hx.2 z
  exact ⟨⟨k, Nat.lt_succ_of_le le⟩, hi z _ x f⟩

/-- Conversely, given any such boxes and restricting labels
to a compact set (and imposing the usual chip offset condition),
every covered pose is eligible at some common tier. -/
theorem tier_of_covers (r : Station I l y) (h : P.Valid v) (B : P.Boxes v)
    {D : Set (MGL.AutoSpace S.n F)} (hD : IsCompact D) :
    ∃ n, ∀ i (x : r.poses A i),
      (∀ z, (x.pair z).label ∈ D) → x.Inside r.x (r.micro i) A → B.Covers x →
      ⟨i, x⟩ ∈ P.tier r n := by
  obtain ⟨m, hm⟩ := S.levels.exists_superset_of_isCompact hD
  have ef := eventually_all.mpr fun z => eventually_all.mpr fun (k : Fin B.count) =>
    (P.chart z k).boxes_fits (h z k) B.pos (B.centers z k)
  obtain ⟨n, hn, le, le'⟩ := (ef.and ((eventually_ge_atTop m).and
    (eventually_ge_atTop B.count))).exists
  refine ⟨n, fun i x lab inside cov => ⟨⟨?_, inside⟩, ?_⟩⟩
  · intro z
    obtain ⟨k, hk⟩ := cov z
    exact ⟨S.levels.subset le (hm (lab z)), (hn z k _ hk).2⟩
  · intro z
    obtain ⟨k, hk⟩ := cov z
    exact ⟨k, k.isLt.le.trans le', (hn z k _ hk).1⟩

end AnchorCharts

/-! ## Deep anchors fit

For the pressure lower bound we will need eligible-witness
construction: arrays anchored on both sides of the word, at a
sufficiently deep anchor depth, are eligible in the anchor-chart
convention too. We show the required finite-tier containment.
-/

lemma AnchorChart.deep_boxes (hm : Matches r A q) (z : A.slots)
    (g : AnchorChart l (y z)) (h : g.transport.Law (r.v0.tag z)) :
    ∀ᶠ e : ℝ in atTop, ∀ n : ℕ, ∃ c : g.Centers (r.v0.tag z), ∀ᶠ i in q, ∀ x : r.poses A i,
      x.Anchored e n → g.inBoxes 1 c (x.pair z) := by
  classical
  obtain ⟨d, -, depth⟩ := h.depth 1 one_pos
  -- Pay enough depth on the source side. Get centers from
  -- a finite net there (at the limiting tags).
  filter_upwards [eventually_ge_atTop d] with e he n
  obtain ⟨net, -, cover⟩ :=
    anchor_net (fun x : (r.v0.quake z).Pair => x.string g.side) d n
  choose center hc using fun x : (r.v0.quake z).Pair =>
    (depth (.refl _)).2.1 (x.string g.side)
  use net.image center
  filter_upwards [hm z d] with i hi x hx
  obtain ⟨x₀, close⟩ := hi.2 x
  have anc := (close g.side).anchor_iff.mpr ((hx.mono he le_rfl) z g.side)
  obtain ⟨b, hb, sync⟩ := cover x₀ anc
  obtain ⟨y, via⟩ := (depth hi.1).2.1 ((x.pair z).string g.side)
  exact ⟨y, via, center b, Finset.mem_image_of_mem _ hb,
    (depth hi.1).2.2 (hc b) via (sync.symm.trans (close _))⟩

theorem AnchorCharts.deep_fits {P : AnchorCharts l y A}
    (hm : Matches r A q) (h : P.Valid r.v0) :
    ∃ e > (0:ℝ), ∀ n, ∃ m, ∀ᶠ i in q, ∀ x, r.Allows A n i x → x.Anchored e n →
      ⟨i, x⟩ ∈ P.tier r m := by
  -- Only the first chart choice in each slot is needed.
  have ev := eventually_all.mpr fun z => eventually_all.mpr fun k : Fin 1 =>
    (P.chart z k).deep_boxes hm z (h z k)
  obtain ⟨e, he, he'⟩ := ((eventually_gt_atTop 0).and ev).exists
  refine ⟨e, he, fun n => ?_⟩
  choose c hc using fun z k => he' z k n
  let B : P.Boxes r.v0 := ⟨1, one_pos, 1, c⟩
  obtain ⟨m, f⟩ := AnchorCharts.tier_of_covers r h B (S.levels.isCompact n)
  use m
  filter_upwards [eventually_all.mpr fun z => hc z 0] with i hi x allowed anc
  apply f i x (fun z => (allowed.tier z).label) allowed.inside
  exact fun z => ⟨(0 : Fin 1), hi z x anc⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Third
