module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.PatrolAtlas
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# Counting trials on local pieces

Per page-trial, there is one receipt: this trial is offered along the
whole plaque, so its charge is the area of the plaque. All transports
of a receipt are uses of the same receipt.

How about integrating trial counts on *local pieces*? There are only
finitely many receipts read on any such chart, each entry (receipt
read via some marking change) present on an exact plaque mask.
Integrate trial counts there: add up mask areas over these entries,
so allowing repeated trial centers.

We prove here that for **any** packing by such charts the sum of
those integrated trial counts is at most the total receipt charge
(already controlled in the list bound). And dually for countable coverings.
Thus observing in any such charts is consistent with our convention;
one won't see excess trial charges.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Folio

open _root_.MeasureTheory Set MulOpposite Plaque
open scoped ENNReal

variable {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [TopologicalSpace H] [TopologicalSpace J]

/-- An observation piece. -/
structure Chart (G : Geo J D H) (X : Type) [SMul J X] where
  foot : G.Foot
  lot : Set X
  bounded : BoundedPiece J lot

variable {G : Geo J D H} {X : Type} [SMul J X] {ι : Type*}

/-- Transport a center into this piece. -/
def Reads (c : Chart G X) (d : D) (x : X) (h : H) (g : J) : Prop :=
  h ∈ c.foot.mask ∧ g • x ∈ c.lot ∧ G.Blur (op g • G.shift c.foot.base h) d

/-- Disjoint embedded pieces modulo changes of marking and noise. -/
def Packing (q : ι → Chart G X) : Prop :=
  ∀ d x, {p : ι × H × J | Reads (q p.1) d x p.2.1 p.2.2}.Subsingleton

/-- Cover modulo changes of marking and noise. -/
def Cover (q : ι → Chart G X) : Prop :=
  ∀ d x, ∃ i h g, Reads (q i) d x h g

variable (L : Folio G X)

abbrev Receipt := Σ i, ↥(L.trial i)

/-- Total integrated trial count (by receipts). -/
def charge : ℝ≥0∞ := ∑' r : L.Receipt, G.ν (L.foot r.1).mask

/-- How a receipt position appears in a local chart. -/
def Entry (c : Chart G X) (r : L.Receipt) (g : J) (t h : H) : Prop :=
  t ∈ (L.foot r.1).mask ∧
    Reads c (G.shift (L.foot r.1).base t) r.2.val h g

/-- Where in the chart does a receipt appear by transport g? -/
def leaf (c : Chart G X) (r : L.Receipt) (g : J) : Set H :=
  { h | ∃ t, L.Entry c r g t h }

/-- Which receipt positions appear this way? -/
def back (c : Chart G X) (r : L.Receipt) (g : J) : Set H :=
  { t | ∃ h, L.Entry c r g t h }

/-- Integrated trial count in the chart. -/
def tally (c : Chart G X) : ℝ≥0∞ :=
  ∑' r, ∑' g, G.ν (L.leaf c r g)

lemma offers_iff_leaf (c : Chart G X) (h : H) (hh : h ∈ c.foot.mask) (x : X) :
    (x ∈ c.lot ∧ x ∈ L.offers (G.shift c.foot.base h)) ↔
      ∃ (r : L.Receipt) (g : J), h ∈ L.leaf c r g ∧ g • r.2.val = x := by
  constructor
  · rintro ⟨hx,i,g,⟨_,⟨t,m,rfl⟩,b⟩,x,u,rfl⟩
    exact ⟨⟨i,x,u⟩,g,⟨t,m,hh,hx,b⟩,rfl⟩
  · rintro ⟨r,g,⟨t,m,-,hx,b⟩,rfl⟩
    exact ⟨hx,r.1,g,⟨_,⟨t,m,rfl⟩,b⟩,_,r.2.property,rfl⟩

lemma seen_of_leaf {c : Chart G X} {r : L.Receipt} {g : J}
    (h : (L.leaf c r g).Nonempty) : (r.1,g) ∈ L.seen c.foot c.lot := by
  obtain ⟨h,t,m,n,x,b⟩ := h
  exact ⟨⟨h,n,_,⟨t,m,rfl⟩,b⟩,_,r.2.property,x⟩

variable (loc : L.Local)
include loc

lemma leaf_finite (c : Chart G X) :
    {p : L.Receipt × J | (L.leaf c p.1 p.2).Nonempty}.Finite := by
  apply ((loc.finite c.foot c.bounded).biUnion (fun p _ =>
    finite_range (fun x : L.trial p.1 => ((⟨p.1,x⟩ : L.Receipt),p.2)))).subset
  rintro ⟨r,g⟩ h
  exact mem_iUnion₂.mpr ⟨_,L.seen_of_leaf h,r.2,rfl⟩

lemma leaf_jordan (c : Chart G X) (r : L.Receipt) (g : J) :
    IsJordan G.ν (L.leaf c r g) := by
  rcases (L.leaf c r g).eq_empty_or_nonempty with e|⟨_,_,-,-,x,-⟩
  · exact e.symm ▸ IsJordan.empty
  · have : L.leaf c r g = L.patch c.foot r.1 g := by
      ext h
      constructor
      · rintro ⟨t,m,n,-,b⟩
        exact ⟨n,_,⟨t,m,rfl⟩,b⟩
      · rintro ⟨n,_,⟨t,m,rfl⟩,b⟩
        exact ⟨t,m,n,x,b⟩
    exact this.symm ▸ loc.jordan ..

omit loc
variable [TopologicalSpace D] [Group H] (ok : G.OK)
include ok

/-- Transport amounts to left translation on the plaque parameters. -/
lemma entry_transport (c : Chart G X) (r : L.Receipt) (g : J) :
    ∃ k, ∀ t h, L.Entry c r g t h → k * t = h := by
  have base {t h} (m : L.Entry c r g t h) :
      ∃ v, G.view c.foot.base (h * t⁻¹,g,v) = (L.foot r.1).base := by
    obtain ⟨-,-,-,v,e⟩ := m
    change G.view _ (h,g,v) = _ at e
    apply_fun (G.view · (t⁻¹,1,1)) at e
    refine ⟨v,Eq.trans ?_ (ok.view_one _)⟩
    simpa [← ok.as_shift, ok.act] using! e
  by_cases h : ∃ t h, L.Entry c r g t h
  · obtain ⟨t,h,m⟩ := h
    obtain ⟨v,e⟩ := base m
    generalize h * t⁻¹ = k at e
    refine ⟨k,fun t h m => ?_⟩
    obtain ⟨w,f⟩ := base m
    have : k⁻¹ * (h * t⁻¹) = 1 :=
      (ok.free_offset (L.foot r.1).base _ (v⁻¹*w) (by
        simpa [ok.act,← e] using f)).1
    rw [inv_mul_eq_one] at this
    simp [this]
  · exact ⟨1, fun _ _ m => (h ⟨_,_,m⟩).elim⟩

lemma back_transport (c : Chart G X) (r : L.Receipt) (g : J) :
    ∃ k, L.back c r g = (k * ·) ⁻¹' (L.leaf c r g) := by
  obtain ⟨k,tau⟩ := L.entry_transport ok c r g
  refine ⟨k,Set.ext fun t => ?_⟩
  constructor
  · rintro ⟨h,m⟩
    rw [mem_preimage,tau _ _ m]
    exact ⟨_,m⟩
  · rintro ⟨t',m⟩
    obtain rfl := mul_left_cancel (tau _ _ m)
    exact ⟨_,m⟩

variable [MeasurableMul H]

include loc in
lemma back_meas (c : Chart G X) (r : L.Receipt) (g : J) :
    MeasurableSet (L.back c r g) := by
  obtain ⟨k,e⟩ := L.back_transport ok c r g
  rw [e]
  exact (L.leaf_jordan loc ..).measurableSet.preimage (measurable_const_mul _)

lemma sum_tally (q : ι → Chart G X) :
    ∑' i, L.tally (q i) = ∑' r, ∑' i, ∑' g, G.ν (L.back (q i) r g) := by
  unfold tally
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun r => tsum_congr fun i => tsum_congr fun g => ?_
  let := ok.isHaarMeasure
  obtain ⟨k,e⟩ := L.back_transport ok (q i) r g
  rw [e,measure_preimage_mul]

include loc

theorem tally_le {q : ι → Chart G X} (hp : Packing q) :
    ∑' i, L.tally (q i) ≤ L.charge := by
  rw [L.sum_tally ok]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [← ENNReal.tsum_prod,ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let B (p : ι × J) := L.back (q p.1) r p.2
  have hd : (s : Set _).PairwiseDisjoint B := by
    intro p _ p' _ ne
    apply disjoint_left.mpr
    rintro t ⟨h,-,m⟩ ⟨h',-,m'⟩
    have : (p.1,h,p.2) = (p'.1,h',p'.2) := hp _ _ m m'
    exact ne (congrArg (fun z => (z.1,z.2.2)) this)
  rw [← measure_biUnion_finset hd (fun _ _ => L.back_meas loc ok ..)]
  exact measure_mono (iUnion₂_subset fun p _ t m => by
    obtain ⟨_,h,-⟩ := m; exact h)

theorem le_tally [Countable ι] {q : ι → Chart G X} (hc : Cover q) :
    L.charge ≤ ∑' i, L.tally (q i) := by
  rw [L.sum_tally ok]
  refine ENNReal.tsum_le_tsum fun r => ?_
  let S (i : ι) := Prod.snd '' {p : L.Receipt × J | (L.leaf (q i) p.1 p.2).Nonempty}
  have h (i) : (S i).Countable := ((L.leaf_finite loc (q i)).image _).countable
  have sub : ((L.foot r.1).mask : Set H) ⊆ ⋃ i, ⋃ g ∈ S i, L.back (q i) r g := by
    intro t m
    obtain ⟨i,h,g,x⟩ := hc (G.shift (L.foot r.1).base t) r.2.val
    exact mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨g,⟨(r,g),⟨h,t,m,x⟩,rfl⟩,h,m,x⟩⟩
  refine ((measure_mono sub).trans (measure_iUnion_le _)).trans
    (ENNReal.tsum_le_tsum fun i => ?_)
  exact (measure_biUnion_le G.ν (h i) _).trans
    (ENNReal.tsum_comp_le_tsum_of_injective
      (show Function.Injective (fun g : S i => g.val) from Subtype.val_injective)
      (fun g => G.ν (L.back (q i) r g)))

omit loc [MeasurableMul H] [SMul J X]

theorem charge_eq {N : ℝ} (h : HasSum L.cost N) :
    0 ≤ N ∧ L.charge = ENNReal.ofReal N := by
  have nn (i) : 0 ≤ L.cost i := mul_nonneg (Nat.cast_nonneg _) (Geo.Foot.area_nonneg _)
  refine ⟨h.nonneg nn,?_⟩
  rw [← h.tsum_eq,ENNReal.ofReal_tsum_of_nonneg nn h.summable]
  refine (ENNReal.tsum_sigma (fun i (_ : L.trial i) => G.ν (L.foot i).mask)).trans
    (tsum_congr fun i => ?_)
  let := ok.isHaarMeasure
  rw [tsum_fintype,cost,ENNReal.ofReal_mul (Nat.cast_nonneg _),Geo.Foot.area,Measure.real,
    ENNReal.ofReal_toReal (L.foot i).mask.finite]
  simp

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Folio
