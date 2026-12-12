module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.MeanAgreement
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Contraction

/-!
# Mean deficit of a switch
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat

open Presentation Circuit Filter Topology Tensor Tensor.Flat Places ShiftedLattice Figure

variable {ι : Type} {s : Season ι} {v : Profile}

abbrev Costs (s : Season ι) (v : Profile) := ∀ i, Sample v (s.eps i) → ℝ

section mean
variable {μ : ι → Law} {b : ∀ i, JointMean (μ i) v (s.eps i)}
variable {u u' : Costs s v} {f f' : Batch s v → ℝ} {x y : ℝ}

/-- A limiting mean, via actual costs. Cf. Presentation.Batch.Mean (which uses
uniform finite averages rather than arithmetic means). -/
structure Returns (b : ∀ i, JointMean (μ i) v (s.eps i))
    (u : Costs s v) (f : Batch s v → ℝ) (x : ℝ) : Prop where
  point (a : Batch s v) : Tendsto (fun i => u i (a i)) s.U (𝓝 (f a))
  average : Tendsto (fun i => (b i).arch (u i)) s.U (𝓝 x)
  bounded : ∃ C, ∀ᶠ i in (s.U : Filter ι), ∀ a, |u i a| ≤ C

namespace Returns

lemma const (b : ∀ i, JointMean (μ i) v (s.eps i)) (c : ℝ) :
    Returns b (fun _ _ => c) (fun _ => c) c :=
  ⟨fun _ => tendsto_const_nhds, by simp, |c|, .of_forall fun _ _ => le_rfl⟩

lemma add (h : Returns b u f x) (k : Returns b u' f' y) :
    Returns b (fun i a => u i a + u' i a) (fun a => f a + f' a) (x+y) := by
  refine ⟨fun a => (h.point a).add (k.point a),
    by simpa only [mean_add] using h.average.add k.average, ?_⟩
  obtain ⟨c,hc⟩ := h.bounded
  obtain ⟨d,hd⟩ := k.bounded
  exact ⟨c+d, (hc.and hd).mono (fun _ hh a => (abs_add_le ..).trans
    (add_le_add (hh.1 a) (hh.2 a)))⟩

lemma light (h : Returns b u f x) :
    ∀ᶠ i in (s.U : Filter ι), SampleLogBounded (u i) :=
  let ⟨_, hc⟩ := h.bounded
  hc.mono fun _ => SampleLogBounded.bdd _

private lemma uniform (b : ∀ i, JointMean (μ i) v (s.eps i))
    {p : ∀ i, Sample v (s.eps i) → Prop}
    (h : ∀ a : Batch s v, ∀ᶠ i in (s.U : Filter ι), p i (a i)) :
    ∀ᶠ i in (s.U : Filter ι), ∀ a, p i a := by
  have := fun i => (b i).nonempty
  filter_upwards [h (fun i => Classical.epsilon fun a => ¬ p i a)] with i hi a
  by_contra ha
  exact Classical.epsilon_spec (p := fun a => ¬ p i a) ⟨a,ha⟩ hi

lemma le (h : Returns b u f x) (k : Returns b u' f' y) (hf : ∀ a, f a ≤ f' a) : x ≤ y := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  have hu : ∀ᶠ i in (s.U : Filter ι), ∀ a, u i a ≤ u' i a + ε :=
    uniform b fun a => ((h.point a).eventually_lt ((k.point a).add_const ε)
      ((hf a).trans_lt (lt_add_of_pos_right _ he))).mono fun _ => le_of_lt
  have k' := k.add (const b ε)
  apply le_of_tendsto_of_tendsto h.average k'.average
  filter_upwards [hu, h.light, k'.light] with i hi hh hk
  exact (b i).mono hh hk hi

lemma eq (h : Returns b u f x) (k : Returns b u' f' y) (hf : ∀ a, f a = f' a) : x = y :=
  le_antisymm (h.le k (fun a => (hf a).le)) (k.le h (fun a => (hf a).ge))

lemma receipt (b : ∀ i, JointMean (μ i) v (s.eps i))
    (point : ∀ a : Batch s v, Tendsto (fun i => u i (a i)) s.U (𝓝 (f a)))
    (c : ℝ) (bound : ∀ a, |f a| ≤ c) :
    ∃ x, Returns b u f x := by
  let r := c+1
  have hu : ∀ᶠ i in (s.U : Filter ι), ∀ a, |u i a| ≤ r :=
    uniform b fun a => (point a).abs.eventually
      (ge_mem_nhds ((bound a).trans_lt (lt_add_one c)))
  let g i := (b i).arch (u i)
  have hg : ∀ᶠ i in (s.U : Filter ι), g i ∈ Set.Icc (-r) r := by
    filter_upwards [hu] with i hi
    have hl := SampleLogBounded.bdd r hi
    constructor
    · rw [← (b i).const (-r)]
      exact (b i).mono (SampleLogBounded.const _) hl (fun a => (abs_le.mp (hi a)).1)
    · rw [← (b i).const r]
      exact (b i).mono hl (SampleLogBounded.const _) (fun a => (abs_le.mp (hi a)).2)
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -r) (b := r)).ultrafilter_le_nhds' (s.U.map g) hg
  exact ⟨x, point, hx, r, hu⟩

end Returns
end mean

variable {X Y : ThermalReg s.thermalScale} [Sound] [Frames] [HasCellAction]

/-- All the data to compare switches in one season. -/
structure Game (s : Season ι) (v : Profile) extends Twin v s where
  tight : v.Tight
  conic : PeriodRelations.Score.Conic v
  law : ι → Law
  bath : ∀ i, JointMean (law i) v (s.eps i)

namespace Game

variable (t : Game s v)

/-- Observable model deficit. -/
def deficit (p q : Figure s X) (r : ℝ) (a : Batch s v) : ℝ :=
  call (p.pt t.cold) (q.pt t.cold) r - call (p.pt (s.warm a)) (q.pt (s.warm a)) r

lemma deficit_nonneg (p q : Figure s X) (r : ℝ) (a : Batch s v) :
    0 ≤ t.deficit p q r a :=
  sub_nonneg.mpr (t.contract_call a p q r)

/-- Panel cost difference. -/
def scan (v : Profile) (p q : Figure s X) (b : Panel p q) (r : ℝ) : Costs s v :=
  fun i a => b.ice v r i - b.heat r i a

lemma earns (p q : Figure s X) (b : Panel p q) (r : ℝ) :
    ∃ x, Returns t.bath (scan v p q b r) (t.deficit p q r) x :=
  Returns.receipt _ (fun a => (t.cold_calls p q b r).sub (t.warm_calls a p q b r))
    (call (p.pt t.cold) (q.pt t.cold) r) (fun a => by
      rw [abs_of_nonneg (t.deficit_nonneg ..)]
      exact sub_le_self _ (call_nonneg ..))

/-- The central quantity: mean deficit. -/
def loss (p q : Figure s X) (r : ℝ) : ℝ :=
  (t.earns p q (.box ..) r).choose

lemma returns (p q : Figure s X) (r : ℝ) :
    Returns t.bath (scan v p q (.box ..) r) (t.deficit p q r) (t.loss p q r) :=
  (t.earns ..).choose_spec

lemma panel (p q : Figure s X) (b : Panel p q) (r : ℝ) :
    Returns t.bath (scan v p q b r) (t.deficit p q r) (t.loss p q r) := by
  obtain ⟨x,h⟩ := t.earns p q b r
  rwa [← h.eq (t.returns p q r) (fun _ => rfl)]

lemma loss_nonneg (p q : Figure s X) (r : ℝ) : 0 ≤ t.loss p q r :=
  (Returns.const _ 0).le (t.returns p q r) (t.deficit_nonneg p q r)

/-- Zero mean deficit suffices for agreement. -/
lemma agreement {p q : Figure s X} {r : ℝ} (h : t.loss p q r = 0) :
    Tendsto (fun i => (t.bath i).arch fun u => min 1 |scan v p q (.box ..) r i u|)
      s.U (𝓝 0) := by
  have k := t.returns p q r
  rw [h] at k
  obtain ⟨x,u⟩ := Returns.receipt t.bath
    (f := fun a => min 1 |t.deficit p q r a|)
    (u := fun i u => min 1 |scan v p q (.box ..) r i u|)
    (fun a => (tendsto_const_nhds (x := (1:ℝ))).min (k.point a).abs) 1 (fun _ => by
      rw [abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
      exact min_le_left ..)
  have eq : x = 0 :=
    le_antisymm
      (u.le k (fun a => (min_le_right ..).trans_eq (abs_of_nonneg (t.deficit_nonneg ..))))
      ((Returns.const _ 0).le u (fun _ => le_min zero_le_one (abs_nonneg _)))
  exact eq ▸ u.average

lemma loss_reflect (p q : Figure s X) (r : ℝ) : t.loss p q r = t.loss q p (-r) := by
  refine (t.returns ..).eq (t.returns ..) (fun a => ?_)
  unfold deficit
  rw [sub_eq_sub_iff_sub_eq_sub, call_reflect, call_reflect]
  have := t.basic_cold
  have := t.basic_warm a
  rw [vol_shift, vol_shift, Basic.vol_pt, Basic.vol_pt, Basic.vol_pt, Basic.vol_pt]

lemma loss_prod_left (p : Figure s X) (q q' : Figure s Y) (r : ℝ) :
    t.loss (p.prod q) (p.prod q') r = t.loss q q' r := by
  refine (t.returns ..).eq (t.returns ..) (fun a => ?_)
  have := t.basic_cold
  have := t.basic_warm a
  unfold deficit
  rw [Basic.call_prod_left, Basic.call_prod_left]

lemma loss_prod_right (p p' : Figure s X) (q : Figure s Y) (r : ℝ) :
    t.loss (p.prod q) (p'.prod q) r = t.loss p p' r := by
  refine (t.returns ..).eq (t.returns ..) (fun a => ?_)
  have := t.basic_cold
  have := t.basic_warm a
  unfold deficit
  rw [Basic.call_prod_right, Basic.call_prod_right]

lemma loss_relabel (p q : Figure s X) (e : ∀ i, X i ≃ Y i) (r : ℝ) :
    t.loss (p.relabel e) (q.relabel e) r = t.loss p q r := by
  refine (t.returns ..).eq (t.returns ..) (fun a => ?_)
  have := t.basic_cold
  have := t.basic_warm a
  unfold deficit
  rw [Basic.call_relabel, Basic.call_relabel]

lemma loss_congr {p q p' q' : Figure s X}
    (hp : p.pt t.cold = p'.pt t.cold) (hq : q.pt t.cold = q'.pt t.cold) (r : ℝ) :
    t.loss p q r = t.loss p' q' r := by
  refine (t.returns ..).eq (t.returns ..) (fun a => ?_)
  unfold deficit
  rw [hp, hq, DistanceContracts.push_eq (t.contracts a) hp, DistanceContracts.push_eq (t.contracts a) hq]

lemma loss_bound (p q p' q' : Figure s X) (r : ℝ) :
    t.loss p q r ≤ t.loss p' q' r +
      2 * (dist (p.pt t.cold) (p'.pt t.cold) + dist (q.pt t.cold) (q'.pt t.cold)) := by
  refine (t.returns ..).le ((t.returns ..).add (Returns.const ..)) (fun a => ?_)
  have h (m : Model s) :
      |call (p.pt m) (q.pt m) r - call (p'.pt m) (q'.pt m) r| ≤
      dist (p.pt m) (p'.pt m) + dist (q.pt m) (q'.pt m) := by
    simpa only [Real.dist_eq, sub_self, abs_zero, add_zero] using
      dist_call_le (p.pt m) (q.pt m) (p'.pt m) (q'.pt m) r r
  unfold deficit
  linear_combination (abs_le.mp (h t.cold)).2 + (abs_le.mp (h (s.warm a))).1 +
    t.contracts a p p' + t.contracts a q q'

open scoped unitInterval in
/-- Deficits accumulate along a cold chord. -/
lemma loss_chain {p q k : Figure s X} {u : I}
    (hk : k.pt t.cold = CAT.chord (p.pt t.cold) (q.pt t.cold) u) (r : ℝ) :
    t.loss p k (u*r) + t.loss k q ((1-(u:ℝ))*r) ≤ t.loss p q r := by
  refine ((t.returns ..).add (t.returns ..)).le (t.returns ..) (fun a => ?_)
  have H := call_from_chord (q.pt t.cold) (p.pt t.cold) r (σ u)
  rw [CAT.chord_symm, unitInterval.coe_symm_eq] at H
  unfold deficit
  rw [hk, call_to_chord, H]
  have tri := call_triangle (p.pt (s.warm a)) (k.pt (s.warm a)) (q.pt (s.warm a))
    (u*r) ((1-(u:ℝ))*r)
  rw [← add_mul, add_sub_cancel, one_mul] at tri
  linear_combination tri

lemma loss_slide (hX : X.Warm) (c : ∀ i, Config (X i)) (x y z g r : ℝ) :
    t.loss (signed hX c (x+g) (y+g)) (signed hX c (x+g) (z+g)) r =
      t.loss (signed hX c x y) (signed hX c x z) r := by
  let p a := signed hX c x a
  let q a := signed hX c (x+g) (a+g)
  let k i := g * s.eps i
  have mk : s.Mild (fun i => |k i + 0| / s.eps i) := by
    refine (s.mild_const |g|).of_le (fun i => ?_)
    rw [add_zero, div_le_iff₀ (s.eps_pos i)]
    rw [show k i = g * s.eps i from rfl]
    rw [abs_mul, abs_of_pos (s.eps_pos i)]
  let b : Panel (q y) (q z) := Board.std _ _ _ mk
  have eq (a i) : (q a).tile i = ((p a).tile i).slide (k i) := by
    change Tile.signed (c i) _ _ = (Tile.signed (c i) _ _).slide _
    rw [Tile.slide_signed, show k i = g * s.eps i from rfl]
    rw [add_mul, add_mul, add_comm (x * _), add_comm (a * _)]
  apply tendsto_nhds_unique (t.panel _ _ b r).average
  refine (t.returns (p y) (p z) r).average.congr' ?_
  filter_upwards [(t.returns (p y) (p z) r).light] with i hi
  refine ((t.bath i).stationary (wall (k i)) hi).symm.trans ?_
  congr 1
  ext a
  symm
  change ((q y).tile i).ice ((q z).tile i) (k i + 0) r v (s.side i) -
    ((q y).tile i).heat ((q z).tile i) (k i + 0) r ⟨_, a.P, s.side i⟩ = _
  rw [eq, eq, Tile.ice_slide _ _ _ _ _ t.tight t.conic, Tile.heat_slide _ _ _ _ _ (t.bath i)]
  rfl

end Game

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat
