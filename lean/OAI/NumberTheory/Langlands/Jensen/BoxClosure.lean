module

public import OAI.NumberTheory.Langlands.JensenReg
public import OAI.NumberTheory.Langlands.BTMetric
public import OAI.NumberTheory.Langlands.BLine.BoxBasic
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.BLine.PSH

/-!
# Uniform closure on boxes

Families on a curve approximable uniformly on classical points in each box
by families satisfying a given predicate (which may also depend on
the box). Used to pass to weak limits, in particular in the
rank metric on cells as opposed to d₂.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Jensen

open BLine Filter Set Topology

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {U V : Set (BLine K)}
variable {X Y Z : Type*}
  {d : X → X → ℝ} {e : Y → Y → ℝ} {r : Z → Z → ℝ}
  {P : Set (BLine K) → (K → X) → Prop} {Q : Set (BLine K) → (K → Y) → Prop}
  {R : Set (BLine K) → (K → Z) → Prop}
  {x w : K → X} {y : K → Y}

structure BoxClosure (d : X → X → ℝ) (U : Set (BLine K))
    (P : Set (BLine K) → (K → X) → Prop) (x : K → X) : Prop where
  approx (b : Box K) : b.set ⊆ U → ∀ ε : ℝ, 0 < ε → ∃ w, P b.set w ∧
    ∀ z, pt z ∈ b.set → d (x z) (w z) ≤ ε

namespace BoxClosure

lemma mono (hx : BoxClosure d U P x) (h : V ⊆ U) :
    BoxClosure d V P x :=
  ⟨fun b hb => hx.approx b (hb.trans h)⟩


lemma congr (hx : BoxClosure d U P x) (h : ∀ z, pt z ∈ U → x z = w z) :
    BoxClosure d U P w := by
  refine ⟨fun b hb ε he => ?_⟩
  obtain ⟨_, pt0, h0⟩ := hx.approx b hb ε he
  refine ⟨_, pt0, fun z hz => ?_⟩
  rw [← h z (hb hz)]
  exact h0 z hz

lemma map_mul (hx : BoxClosure d U P x) (f : K → X → Y)
    (hf : ∀ {S}, S ⊆ U → ∀ {v}, P S v → Q S (fun z => f z (v z)))
    {c : ℝ} (hc : 0 < c) (lip : ∀ z s t, e (f z s) (f z t) ≤ c * d s t) :
    BoxClosure e U Q (fun z => f z (x z)) := by
  refine ⟨fun b hb ε he => ?_⟩
  obtain ⟨v, pv, hv⟩ := hx.approx b hb (ε / c) (by positivity)
  refine ⟨_, hf hb pv, fun z hz => (lip ..).trans ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hc).mp (hv z hz)

lemma map (hx : BoxClosure d U P x) (f : K → X → Y)
    (hf : ∀ {S}, S ⊆ U → ∀ {v}, P S v → Q S (fun z => f z (v z)))
    (lip : ∀ z s t, e (f z s) (f z t) ≤ d s t) :
    BoxClosure e U Q (fun z => f z (x z)) :=
  hx.map_mul f hf zero_lt_one fun z s t => by simpa using lip z s t


lemma map₂_mul (hx : BoxClosure d U P x) (hy : BoxClosure e U Q y) (f : X → Y → Z)
    (hf : ∀ {S}, S ⊆ U → ∀ {v w}, P S v → Q S w → R S (fun z => f (v z) (w z)))
    {c : ℝ} (hc : 0 < c) (lip : ∀ s s' t t', r (f s t) (f s' t') ≤ c * (d s s' + e t t')) :
    BoxClosure r U R (fun z => f (x z) (y z)) := by
  refine ⟨fun b hb ε he => ?_⟩
  obtain ⟨v, pv, hv⟩ := hx.approx b hb (ε / c / 2) (by positivity)
  obtain ⟨w, pw, hw⟩ := hy.approx b hb (ε / c / 2) (by positivity)
  refine ⟨_, hf hb pv pw, fun z hz => (lip ..).trans ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hc).mp ((add_le_add (hv z hz) (hw z hz)).trans_eq (add_halves _))

lemma map₂ (hx : BoxClosure d U P x) (hy : BoxClosure e U Q y) (f : X → Y → Z)
    (hf : ∀ {S}, S ⊆ U → ∀ {v w}, P S v → Q S w → R S (fun z => f (v z) (w z)))
    (lip : ∀ s s' t t', r (f s t) (f s' t') ≤ d s s' + e t t') :
    BoxClosure r U R (fun z => f (x z) (y z)) :=
  hx.map₂_mul hy f hf zero_lt_one fun s s' t t' => by simpa using lip s s' t t'


lemma of_approx_triangle (triangle : ∀ s t u, d s u ≤ d s t + d t u)
    (h : ∀ b : Box K, b.set ⊆ U → ∀ ε > 0, ∃ w, BoxClosure d b.set P w ∧
      ∀ z, pt z ∈ b.set → d (x z) (w z) ≤ ε) :
    BoxClosure d U P x := by
  refine ⟨fun b hb ε he => ?_⟩
  obtain ⟨w, cw, hw⟩ := h b hb _ (half_pos he)
  obtain ⟨v, pv, hv⟩ := cw.approx b Subset.rfl _ (half_pos he)
  exact ⟨v, pv, fun z hz => ((triangle ..).trans (add_le_add (hw z hz) (hv z hz))).trans_eq
    (add_halves _)⟩

lemma wpsh [IsAlgClosed K] [CompleteSpace K] {f : K → ℝ}
    (hU : IsOpen U)
    (h : BoxClosure (fun a b => |a - b|) U (fun S => WPSHOn (interior S)) f) :
    WPSHOn U f := by
  intro p hp
  obtain ⟨b,hp,hb⟩ := exists_box (hU.mem_nhds hp)
  refine wpshAt_of_uniform (isOpen_interior.mem_nhds hp) fun ε he => ?_
  obtain ⟨_, hf, k⟩ := h.approx b hb ε he
  exact ⟨_, hf, fun z hz => k z (interior_subset hz)⟩

variable [Lattice X] [Ranked X]

lemma of_rdist (hx : ∀ {S}, S ⊆ U → P S x) : BoxClosure rdist U P x :=
  ⟨fun _ hb _ he => ⟨x, hx hb, fun _ _ => (rdist_self _).trans_le he.le⟩⟩


lemma rdist_sup_le (s s' t t' : X) :
    rdist (s ⊔ t) (s' ⊔ t') ≤ rdist s s' + rdist t t' :=
  (le_add_of_nonneg_right (rdist_nonneg ..)).trans (rdist_sup_add_rdist_inf ..)

lemma rdist_inf_le (s s' t t' : X) :
    rdist (s ⊓ t) (s' ⊓ t') ≤ rdist s s' + rdist t t' :=
  (le_add_of_nonneg_left (rdist_nonneg ..)).trans (rdist_sup_add_rdist_inf ..)

lemma gap_le (s s' t t' : X) :
    |gap s t - gap s' t'| ≤ rdist s s' + rdist t t' := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [gap_triangle s s' t, gap_triangle s' t' t,
      gap_le_rdist s s', gap_le_rdist t' t, rdist_comm t t']
  · linarith [gap_triangle s' s t', gap_triangle s t t',
      gap_le_rdist s' s, gap_le_rdist t t', rdist_comm s s']

variable [BT X] [MetricSpace X] [BTMetric X]

lemma of_approx_dist
    (h : ∀ b : Box K, b.set ⊆ U → ∀ ε > 0, ∃ w, BoxClosure rdist b.set P w ∧
      ∀ z, pt z ∈ b.set → dist (x z) (w z) ≤ ε) :
    BoxClosure rdist U P x := by
  refine of_approx_triangle rdist_triangle fun b hb ε he => ?_
  have hp : 0 < √(BT.mass X) + 1 := by positivity
  obtain ⟨w,pw,hw⟩ := h b hb _ (div_pos he hp)
  refine ⟨w,pw,fun z hz => (BTMetric.rdist_le_dist ..).trans ?_⟩
  nlinarith [(le_div_iff₀ hp).mp (hw z hz), show 0 ≤ dist (x z) (w z) from dist_nonneg]


variable [Zero X] [IsAlgClosed K]

lemma cont_rdist (hx : BoxClosure rdist U P x) (hU : IsOpen U)
    (hr : ∀ {S v}, P S v → RegOn S v) {z : K} (hz : pt z ∈ U) :
    Tendsto (fun t => rdist (x t) (x z)) (𝓝 z) (𝓝 0) := by
  obtain ⟨b,hz,hb⟩ := exists_box (hU.mem_nhds hz)
  have hzb := interior_subset hz
  have hnear := (tendsto_pt_cn _).eventually (mem_interior_iff_mem_nhds.mp hz)
  rw [cn_pt] at hnear
  refine tendsto_order.mpr ⟨fun _ hn => Eventually.of_forall fun _ =>
    hn.trans_le (rdist_nonneg ..), fun ε he => ?_⟩
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨w,pw,hw⟩ := hx.approx b hb _ he'
  have c : Tendsto (fun t => rdist (w t) (w z)) (𝓝 z) (𝓝 0) := by
    rw [← rdist_self (w z)]
    exact BTMetric.continuous_rdist.continuousAt.tendsto.comp
      (((hr pw).cont z hzb).tendsto.prodMk_nhds tendsto_const_nhds)
  filter_upwards [hnear, c.eventually (gt_mem_nhds he')] with t ht ht'
  change rdist (w t) (w z) < ε / 3 at ht'
  linarith only [rdist_triangle (x t) (w t) (x z), rdist_triangle (w t) (w z) (x z),
    ht', hw t ht, hw z hzb, rdist_comm (w z) (x z)]


omit [IsAlgClosed K] in
lemma reg_of_cont_rdist
    (hc : ∀ z, pt z ∈ U → Tendsto (fun t => rdist (x t) (x z)) (𝓝 z) (𝓝 0))
    (hb : ∀ p ∈ U, ∃ a b, ∀ᶠ z in p.cn, x z ∈ Icc a b) :
    RegOn U x where
  cont z hz := by
    obtain ⟨a,b,h⟩ := hb _ hz
    rw [cn_pt] at h
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero,
      BTMetric.tendsto_dist_iff_of_mem_Icc h (Eventually.of_forall fun _ => h.self_of_nhds)]
    exact hc z hz
  bounded p hp := by
    obtain ⟨a,b,h⟩ := hb _ hp
    use dist a b + dist a 0
    filter_upwards [h] with z hz
    refine (dist_triangle ..).trans (add_le_add ?_ le_rfl)
    exact BTMetric.dist_le_of_mem_Icc hz ⟨le_rfl, hz.1.trans hz.2⟩

end BoxClosure

end OAI.NumberTheory.Langlands.Jensen
