module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Chart
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Call
public import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Analysis.Convex.Deriv

/-!
Consequences of a soft cap.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

open Crystal

private lemma comparison {f g g' : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t > 0, HasDerivAt g (g' t) t)
    (s : ∀ t > 0, ∀ u < t, f t - f u ≤ (t-u) * g' t)
    (h0 : f 0 ≤ g 0) {t : ℝ} (ht : 0 < t) : f t ≤ g t := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let r := ε/t
  let F (u : ℝ) := f u - g u - r*u
  have : Continuous F := (hf.sub hg).sub (continuous_const.mul continuous_id')
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le) this.continuousOn
  rcases hx.1.eq_or_lt with rfl | hx0
  · have h : F t ≤ F 0 := hmax (right_mem_Icc.mpr ht.le)
    unfold F at h
    rw [show r*t=ε from div_mul_cancel₀ _ ht.ne'] at h
    linarith
  have h : g' x ≤ g' x - r := by
    apply le_of_tendsto ((hd x hx0).tendsto_slope.mono_left (nhdsLT_le_nhdsNE _))
    filter_upwards [Ioo_mem_nhdsLT hx0] with u hu
    rw [slope_comm, slope_def_field, div_le_iff₀ (sub_pos.mpr hu.2)]
    have m : F u ≤ F x := hmax (show u ∈ Icc 0 t from ⟨hu.1.le,hu.2.le.trans hx.2⟩)
    unfold F at m
    linarith [s x hx0 u hu.2]
  linarith [show 0 < r from div_pos hε ht]

variable {α : Type*} [Lattice α] [Ranked α] [OrderBot α]

lemma gap_subtract {x y : α} (h : y ≤ x) : gap x y = gap x ⊥ - gap y ⊥ := by
  simp only [gap_eq, sup_eq_left.mpr h, sup_bot_eq]; ring

variable [Lowers α] {ι F : Type} {K : Set (ι → ℝ)} {D : (ι → ℝ) → ℝ → α}
  {z : ι → ℝ} {c h : ℝ}

lemma cost_convex (q : Declines K D) (hz : z ∈ K) (w : α) :
    ConvexOn ℝ univ (fun h => gap (D z h) w) :=
  (q.beam hz).path.convexOn_gap _

lemma tail_cost (q : Declines K D) (hz : z ∈ K) :
    TailLE (D z h) ⊥ c ↔ ∀ u < h, gap (D z h) ⊥ - gap (D z u) ⊥ ≤ (h-u) * c := by
  constructor
  · intro g u hu
    have e := g _ (sub_pos.mpr hu)
    rwa [q.clip_eq hz _ (sub_pos.mpr hu).le, sub_sub_cancel,
      gap_subtract (q.mono hz hu.le)] at e
  · intro g t ht
    rw [q.clip_eq hz _ ht.le, gap_subtract (q.mono hz (sub_le_self h ht.le))]
    simpa only [sub_sub_cancel] using g _ (sub_lt_self h ht)

lemma tail_deriv (q : Declines K D) (hz : z ∈ K) {d : ℝ}
    (hd : HasDerivAt (fun h => gap (D z h) ⊥) d h) :
    TailLE (D z h) ⊥ c ↔ d ≤ c := by
  rw [tail_cost q hz]
  constructor
  · intro g
    apply le_of_tendsto (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _))
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [slope_comm, slope_def_field, div_le_iff₀ (sub_pos.mpr hu), mul_comm]
    exact g u hu
  · intro hd' u hu
    rw [mul_comm, ← div_le_iff₀ (sub_pos.mpr hu)]
    apply le_trans _ hd'
    simpa [slope_def_field] using (cost_convex q hz ⊥).slope_le_of_hasDerivWithinAt
      trivial trivial hu hd.hasDerivWithinAt

lemma tail_free (q : Declines K D) (hz : z ∈ K) (hh : h ≤ 0) : TailLE (D z h) ⊥ 0 := by
  rw [tail_cost q hz]
  intro u hu
  rw [q.free hz hh, q.free hz (hu.le.trans hh), sub_self, mul_zero]

variable [Fintype ι]

lemma cap_le (p : SoftCap K D c) (q : Declines K D) (hz : z ∈ K) (h : ℝ) :
    gap (D z h) ⊥ ≤ c * simplexCall z h := by
  rcases le_or_gt h 0 with hh | hh
  · rw [q.free hz hh, gap_self, call_free z hh, mul_zero]
  exact comparison (q.continuous_gap hz ⊥) (continuous_const.mul (call_cont z))
    (fun _ ht => (call_deriv z ht).const_mul c)
    (fun t _ => (tail_cost q hz).mp (p z hz t))
    (by change _ ≤ c * simplexCall z 0; rw [q.zero hz, gap_self, call_free z le_rfl, mul_zero]) hh

omit [Lowers α] in
lemma Clear.deriv (p : Clear K D c) (hz : z ∈ K) (hh : 0 < h) :
    HasDerivAt (fun h => gap (D z h) ⊥) (c * simplexVol z h) h := by
  simp only [p z hz]
  exact (call_deriv z hh).const_mul c

lemma Clear.soft (p : Clear K D c) (q : Declines K D) : SoftCap K D c := by
  intro z hz h
  rcases le_or_gt h 0 with hh | hh
  · rw [simplexVol_of_nonpos _ hh, mul_zero]
    exact tail_free q hz hh
  exact (tail_deriv q hz (p.deriv hz hh)).mpr le_rfl

variable [Preorder F] [Zero F] {δ : F → ℝ} {G : Chart ι F α}

lemma Tidy.clear (q : Tidy K δ G) (h : Clear K (G 0) c) (s : F) :
    Clear K (G s) (δ s * c) :=
  fun _ hz _ => by rw [q.scale hz, h _ hz, mul_assoc]

lemma Tidy.soft (q : Tidy K δ G) (h : SoftCap K (G 0) c) (s : F) (hs : 0 ≤ δ s) :
    SoftCap K (G s) (δ s * c) := by
  intro z hz b
  rw [tail_cost (q.outline s).toDeclines hz]
  intro u hu
  rw [q.scale hz, q.scale hz s u, ← mul_sub]
  exact (mul_le_mul_of_nonneg_left
    ((tail_cost (q.outline 0).toDeclines hz).mp (h z hz b) u hu) hs).trans_eq (by ring)

omit [Fintype ι] in
lemma Tidy.restrict (q : Tidy K δ G) {A} (h : A ⊆ K) : Tidy A δ G :=
  ⟨fun s => (q.outline s).restrict h, fun hz => q.anti (h hz), fun hz => q.scale (h hz)⟩

private lemma ratio_mono {f : ℝ → ℝ} {A : ℝ} (hf : ConvexOn ℝ (Ioi 0) f)
    (hA : ∀ t > 0, f t ≤ A * t) : MonotoneOn (fun t => f t / t) (Ioi 0) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  have h : (f x - A * 0) * (y-x) ≤ (f y - f x) * (x - 0) := by
    have g : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    apply le_of_tendsto_of_tendsto (((g.const_mul A).const_sub (f x)).mul_const (y-x))
      ((g.const_sub x).const_mul (f y-f x))
    filter_upwards [Ioo_mem_nhdsGT hx] with t ht
    apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (hA t ht.1) _) (sub_pos.mpr hxy).le)
    exact (div_le_div_iff₀ (sub_pos.mpr ht.2) (sub_pos.mpr hxy)).mp
      (hf.slope_mono_adjacent ht.1 hy ht.2 hxy)
  rw [div_le_div_iff₀ hx hy]
  linarith

private lemma ratio_touch {f : ℝ → ℝ} {A : ℝ} (hf : ConvexOn ℝ (Ioi 0) f)
    (hA : ∀ t > 0, f t ≤ A * t) (h : f 1 = A) {t} (ht : 0 < t) :
    f t = A * t := by
  apply (hA t ht).antisymm
  rcases lt_or_ge t 1 with ht' | ht'
  · have e := hf.slope_mono_adjacent ht (show (0:ℝ) < 2 from two_pos) ht' (by norm_num)
    rw [div_le_div_iff₀ (sub_pos.mpr ht') (by norm_num), h] at e
    linarith [mul_le_mul_of_nonneg_right (hA 2 two_pos) (sub_pos.mpr ht').le]
  · rw [← le_div_iff₀ ht]
    simpa [h] using ratio_mono hf hA (show (0:ℝ) < 1 from one_pos) ht ht'

variable (k : GoodCone K) (q : Outline K D) (p : SoftCap K D c) (hz : z ∈ K) (h : ℝ)
include k q hz

omit [Fintype ι] in
private lemma radial_cost_convex :
    ConvexOn ℝ (Ioi 0) (fun t => gap (D (t • z) (t*h)) ⊥) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro t ht u hu a b ha hb he
  simp only [smul_eq_mul, add_mul, mul_assoc, add_smul, mul_smul]
  exact (q.convex_gap k.convex ⊥).2 (x := (t • z, t*h)) (y := (u • z, u*h))
    ⟨k.smul_mem ht hz, trivial⟩ ⟨k.smul_mem hu hz, trivial⟩ ha hb he

include p

private lemma radial_cost_le (t) (ht : 0 < t) :
    gap (D (t • z) (t*h)) ⊥ ≤ c * simplexCall z h * t := by
  apply (cap_le p q.toDeclines (k.smul_mem ht hz) _).trans_eq
  rw [call_radial _ _ ht]; ring

lemma radial_cost_mono :
    MonotoneOn (fun t => gap (D (t • z) (t*h)) ⊥ / t) (Ioi (0:ℝ)) :=
  ratio_mono (radial_cost_convex k q hz h) (radial_cost_le k q p hz h)

lemma radial_cost_touch (hh : gap (D z h) ⊥ = c * simplexCall z h) {t : ℝ} (ht : 0 < t) :
    gap (D (t • z) (t*h)) ⊥ = t * gap (D z h) ⊥ := by
  rw [hh, mul_comm t (c * _)]
  exact ratio_touch (radial_cost_convex k q hz h) (radial_cost_le k q p hz h)
    (by simpa using hh) ht

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent

/-!
Squeezing chart values as depth varies.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

open Crystal
variable {ι : Type}

/-- A convex cone of valid depths; doesn't need to be open here. -/
structure Region (K : Set (ι → ℝ)) : Prop where
  convex : Convex ℝ K
  pos {z} : z ∈ K → ∀ i, 0 < z i
  radial {r : ℝ} {z} : 0 < r → z ∈ K → r • z ∈ K

variable {K : Set (ι → ℝ)} {z y : ι → ℝ}

lemma region (k : GoodCone K) : Region K :=
  ⟨k.convex, @k.pos, @k.smul_mem⟩

lemma region_wing (k : GoodCone K) : Region (wing K) :=
  ⟨k.convex_wing, fun hz => hz.2, k.wing_smul⟩

variable {α : Type*} [Lattice α] [Ranked α] [OrderBot α] [Lowers α]
  {D : (ι → ℝ) → ℝ → α} (k : Region K) (q : Outline K D) {b h : ℝ}
include k q

lemma nested (hz : z ∈ K) (hy : y ∈ K) (le : b ≤ h) (comp : ∀ i, b * y i ≤ h * z i) :
    D z b ≤ D y h := by
  rcases le_or_gt b 0 with hb | hb
  · rw [q.free hz hb]
    exact bot_le
  have hh := hb.trans_le le
  let r := b / h
  have hr : 0 < r := div_pos hb hh
  have g : r • y ≤ z := fun i => by
    change b / h * y i ≤ z i
    rw [div_mul_eq_mul_div, div_le_iff₀ hh, mul_comm (z i)]
    exact comp i
  apply (q.anti (k.radial hr hy) hz g b).trans
  simpa only [show r*h = b from div_mul_cancel₀ _ hh.ne'] using
    q.radial hy hr ((div_le_one hh).mpr le) h

variable [Fintype ι]

lemma eventually_nested (hz : z ∈ K) (hy : y ∈ K) (b : ℝ) :
    ∀ᶠ h in atTop, D z b ≤ D y h := by
  have : ∀ᶠ h in atTop, ∀ i, b * y i / z i ≤ h :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop b, this] with h le comp
  exact nested k q hz hy le (fun i => (div_le_iff₀ (k.pos hz i)).mp (comp i))

variable {J : Type*} {l : Filter J} {x : J → ι → ℝ} {a : J → ℝ}

lemma eventually_above (hz : z ∈ K) (hx : ∀ᶠ j in l, x j ∈ K)
    (tx : Tendsto x l (𝓝 z)) (ta : Tendsto a l (𝓝 b)) (lt : h < b) :
    ∀ᶠ j in l, D z h ≤ D (x j) (a j) := by
  have g : ∀ᶠ j in l, ∀ i, h * x j i < a j * z i := by
    apply eventually_all.mpr
    intro i
    exact Tendsto.eventually_lt ((tendsto_pi_nhds.mp tx i).const_mul h) (ta.mul_const _)
      (mul_lt_mul_of_pos_right lt (k.pos hz i))
  filter_upwards [hx, ta.eventually (lt_mem_nhds lt), g]
  exact fun _ hx hh cmp => nested k q hz hx hh.le fun i => (cmp i).le

lemma eventually_below (hz : z ∈ K) (hx : ∀ᶠ j in l, x j ∈ K)
    (tx : Tendsto x l (𝓝 z)) (ta : Tendsto a l (𝓝 b)) (lt : b < h) :
    ∀ᶠ j in l, D (x j) (a j) ≤ D z h := by
  have g : ∀ᶠ j in l, ∀ i, a j * z i < h * x j i := by
    apply eventually_all.mpr
    intro i
    exact Tendsto.eventually_lt (ta.mul_const _) ((tendsto_pi_nhds.mp tx i).const_mul h)
      (mul_lt_mul_of_pos_right lt (k.pos hz i))
  filter_upwards [hx, ta.eventually (gt_mem_nhds lt), g]
  exact fun _ hx hh cmp => nested k q hx hz hh.le fun i => (cmp i).le

variable [MetricSpace α] [RankMetric α]

lemma tends_depth (hz : z ∈ K) (hx : ∀ᶠ j in l, x j ∈ K)
    (tx : Tendsto x l (𝓝 z)) (ta : Tendsto a l (𝓝 b)) :
    Tendsto (fun j => D (x j) (a j)) l (𝓝 (D z b)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have t := (q.continuous_gap hz ⊥).tendsto b
  obtain ⟨u, hu, hu'⟩ : ∃ u < b, gap (D z b) ⊥ - ε/2 < gap (D z u) ⊥ :=
    ((show ∀ᶠ u in 𝓝[<] b, u < b from self_mem_nhdsWithin).and
      ((t.mono_left nhdsWithin_le_nhds).eventually_const_lt
        (sub_lt_self _ (half_pos hε)))).exists
  obtain ⟨v, hv, hv'⟩ : ∃ v > b, gap (D z v) ⊥ < gap (D z b) ⊥ + ε/2 :=
    ((show ∀ᶠ v in 𝓝[>] b, b < v from self_mem_nhdsWithin).and
      ((t.mono_left nhdsWithin_le_nhds).eventually_lt_const
        (lt_add_of_pos_right _ (half_pos hε)))).exists
  filter_upwards [eventually_above k q hz hx tx ta hu, eventually_below k q hz hx tx ta hv]
    with j lo hi
  rw [dist_eq_rdist, rdist]
  apply lt_of_le_of_lt (add_le_add (gap_mono_left hi _) (gap_anti_right lo _))
  rw [gap_subtract (q.mono hz hv.le), gap_subtract (q.mono hz hu.le)]
  linarith

lemma continuous_fee (hz : z ∈ K) : Continuous (D z) :=
  continuous_iff_continuousAt.mpr fun _ =>
    tends_depth k q hz (Eventually.of_forall fun _ => hz) tendsto_const_nhds tendsto_id

omit k q

omit [OrderBot α] [Lowers α] in
lemma tends_gap {x y : J → α} {u v : α} (tx : Tendsto x l (𝓝 u)) (ty : Tendsto y l (𝓝 v)) :
    Tendsto (fun j => gap (x j) (y j)) l (𝓝 (gap u v)) :=
  (continuous_gap.tendsto _).comp (tx.prodMk_nhds ty)

lemma tends_wing (k : GoodCone K) (q : Outline (wing K) D) (hz : z ∈ wing K) (h : ℝ) :
    Tendsto (fun y => D y h) (𝓝[K] z) (𝓝 (D z h)) :=
  tends_depth (region_wing k) q hz (mem_of_superset self_mem_nhdsWithin (fun _ => k.toWing))
    nhdsWithin_le_nhds tendsto_const_nhds

omit [MetricSpace α] [RankMetric α] in
lemma Clear.winged (k : GoodCone K) (q : Outline (wing K) D) {c : ℝ} (p : Clear K D c) :
    Clear (wing K) D c := by
  let := Ranked.metricSpace α
  intro z hz h
  have : (𝓝[K] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz.1
  refine tendsto_nhds_unique_of_eventuallyEq (tends_gap (tends_wing k q hz h) tendsto_const_nhds)
    (show Tendsto (fun y => c * simplexCall y h) (𝓝[K] z) _ from ?_) ?_
  · have t : Tendsto (fun y => (y,h)) (𝓝[K] z) (𝓝 (z,h)) :=
      Tendsto.prodMk_nhds (show Tendsto (fun y => y) (𝓝[K] z) (𝓝 z) from nhdsWithin_le_nhds)
        tendsto_const_nhds
    exact ((call_contAt hz.2 h).tendsto.comp t).const_mul c
  · filter_upwards [self_mem_nhdsWithin] with y hy using p y hy _

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
