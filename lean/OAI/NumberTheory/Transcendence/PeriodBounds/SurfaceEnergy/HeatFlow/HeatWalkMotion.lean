module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatOpenComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatWalkDistance

/-!
# Motion estimate for disk walks

Compare pointwise squared distance throughout a stationary W-disk to
a growing exponential barrier, then iterate.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u

variable {k : Kind} {r : ℝ} {p x : k.Plane}

lemma gauge_side (hx : dist x p = r) : gauge p x = dial k r := by
  rw [gauge,dist_comm,hx]

lemma walk_const [Keel] [QuotientMetricLaws] {X : Type*} [MetricSpace X] [WSpace X] [DiskSpace X]
    (hr : 0 < r) (n : ℕ) (z : X) :
    walk r n (fun _ : k.Plane => z) = (fun _ => z) := by
  refine funext (walk_mem continuous_const (s := {z}) ?_ (fun _ => rfl) hr n)
  rintro u hu
  rw [show u = ContinuousMap.const _ z from ContinuousMap.ext hu, wCenter_const]
  rfl

lemma pool_const {X : Type*} [MetricSpace X] [WSpace X] (z : X) :
    Pool p r (fun _ => z) (fun _ => z) :=
  ⟨.const _, fun _ _ => rfl, fun h => h.locallyLipschitzOn⟩

section
variable
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X] [PureSpace X]

omit [CompleteSpace X] [PureSpace X] [DiskSpace X] in
lemma Pool.stands [Keel] (m : Face k) {B : Form X} (hb : B.Valid)
    {f w : k.Plane → X} (hw : Pool p r f w) (hf : LocallyLipschitz f) :
    Stands m (ball p r) (fun _ => w) := by
  have mv : MapsTo m.c (canvas m (ball p r)) (ball p r) :=
    mapsTo_iff_image_subset.mpr coordinateImage_image.le
  exact Warm.stationary
    ((hw.weakHarmonic m.c).mono fun _ hz =>
      ⟨coordinateImage_source hz, ball_subset_closedBall (mv hz)⟩)
    (MeshCosts.ll_comp (hw.inner hf) ((tile_LL m.c).mono coordinateImage_source) mv)
    (m.w_cont.mono coordinateImage_source) (fun _ hz => m.w_pos (coordinateImage_source hz)) hb

variable [Keel] [QuotientMetricLaws] [Comparison.{u}]

lemma Pool.still (m : Face k) {B : Form X} (hb : B.Valid)
    {f w : k.Plane → X} (hw : Pool p r f w) (hf : LocallyLipschitz f)
    {g v : k.Plane → X} (hv : Pool p r g v) (hl : LocallyLipschitz g) (H : k.Plane → ℝ)
    (hg : ∀ t, ∀ x ∈ closedBall p r, Grade m (fun _ => H) t x 0)
    (hs : ∀ x ∈ sphere p r, dist (f x) (g x) ^ 2 ≤ H x)
    (hx : x ∈ closedBall p r) :
    dist (w x) (v x) ^ 2 ≤ H x := by
  let := Keel.proper k
  refine Sketch.steady (isCompact_closedBall ..) isOpen_ball ball_subset_closedBall
    ((hw.stands m hb hf).sketch isOpen_ball (hv.stands m hb hl))
    (fun y hy => ((hw.weakHarmonic.continuousOn y hy).dist (hv.weakHarmonic.continuousOn y hy)).pow 2)
    hg ?_ hx
  intro y hy hy'
  have e : y ∈ sphere p r := (mem_closedBall.mp hy).antisymm (not_lt.mp hy')
  rw [hw.eq e,hv.eq e]
  exact hs y e

lemma Pool.cylinder (m : Face k) {B : Form X} (hb : B.Valid)
    {f w : k.Plane → X} (hw : Pool p r f w) (hf : LocallyLipschitz f)
    {F : ℝ → k.Plane → X} (hF : Stands m (ball p r) F)
    (cF : ContinuousOn (Function.uncurry F) (Ici 0 ×ˢ univ))
    {t T : ℝ} (H : ℝ → k.Plane → ℝ)
    (hg : ∀ t ∈ Icc 0 T, ∀ x ∈ closedBall p r, Grade m H t x 0)
    (hs : ∀ t ∈ Icc 0 T, ∀ x ∈ sphere p r, dist (f x) (F t x) ^ 2 ≤ H t x)
    (hi : ∀ x ∈ closedBall p r, dist (w x) (F 0 x) ^ 2 ≤ H 0 x)
    (ht : t ∈ Icc 0 T) (hx : x ∈ closedBall p r) :
    dist (w x) (F t x) ^ 2 ≤ H t x := by
  let := Keel.proper k
  refine Sketch.compare (isCompact_closedBall ..) isOpen_ball ball_subset_closedBall
    ((hw.stands m hb hf).sketch isOpen_ball hF) ?_ hg ?_ ht hx
  · intro z hz
    have cw : ContinuousOn (w ∘ Prod.snd) (Icc 0 T ×ˢ closedBall p r) :=
      hw.weakHarmonic.continuousOn.comp continuousOn_snd (fun _ h => h.2)
    exact ((cw z hz).dist (cF.mono (prod_mono Icc_subset_Ici_self (subset_univ _)) z hz)).pow 2
  · rintro t ht y hy (rfl|hy')
    · exact hi y hy
    have e : y ∈ sphere p r := (mem_closedBall.mp hy).antisymm (not_lt.mp hy')
    rw [hw.eq e]
    exact hs t ht y e

end

@[expose] def accel (b : ℝ) := rate b * Real.exp (b*2)
lemma accel_nn {b} (hb : 0 ≤ b) : 0 ≤ accel b :=
  mul_nonneg (rate_nonneg hb) (Real.exp_pos _).le

variable [Keel] [QuotientMetricLaws] [Comparison.{u}]
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X] [PureSpace X]
  {B : Form X} (hv : B.Valid)
include hv

lemma Pool.rise {f w : k.Plane → X} (hw : Pool p r f w) (hf : LocallyLipschitz f)
    {g v : k.Plane → X} (hv' : Pool p r g v) (hl : LocallyLipschitz g)
    {τ : ℝ} (small : r ≤ τ ∨ r ≤ 1 ∧ dial k r ≤ τ)
    (q : k.Plane) {b c : ℝ} (hb : 0 ≤ b)
    (hc : 0 ≤ c) (d : ℝ)
    (hs : ∀ y, dist (f y) (g y) ^ 2 ≤ c * halo q b y + d)
    (hx : x ∈ closedBall p r) :
    dist (w x) (v x) ^ 2 ≤ c * (Real.exp (accel b * τ) * halo q b x) + d := by
  obtain ⟨m⟩ := Face.exists_face k
  have gap (y) (hy : y ∈ closedBall p r) : dist x y ≤ 2*r := by
    linarith [dist_triangle x p y, dist_comm p y, mem_closedBall.mp hx, mem_closedBall.mp hy]
  rcases small with hτ|⟨hr,hτ⟩
  · refine hw.still m hv hf hv' hl (fun _ => _) (fun _ _ _ => .const _) ?_ hx
    intro y hy
    have : 2*b ≤ accel b :=
      (le_add_of_nonneg_right (sq_nonneg b)).trans
        (le_mul_of_one_le_right (rate_nonneg hb) (Real.one_le_exp (by positivity)))
    refine (hs y).trans (add_le_add (mul_le_mul_of_nonneg_left
      ((radialWeight_shift q hb x y (gap y (sphere_subset_closedBall hy))).trans ?_) hc) le_rfl)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp_of_le ?_) (halo_pos ..).le
    rw [← mul_assoc, mul_comm b]
    exact mul_le_mul this hτ (dist_nonneg.trans hx) (accel_nn hb)
  let L := accel b * halo q b x
  have hL : 0 ≤ L := mul_nonneg (accel_nn hb) (halo_pos ..).le
  refine (hw.still m hv hf hv' hl
    (fun y => c * (halo q b y + L * (dial k r - gauge p y)) + d)
    ?_ ?_ hx).trans ?_
  · intro t y hy
    obtain ⟨hn,hb'⟩ := m.radialWeight_jet q y hb
    have : rate b * halo q b y ≤ L := by
      have hxy := (gap y hy).trans (show _ ≤ 2 by linarith)
      exact (mul_le_mul_of_nonneg_left (radialWeight_shift q hb x y hxy) (rate_nonneg hb)).trans_eq
        (by unfold L accel; ring)
    exact ((((Grade.steady hn).add ((Grade.crater p _).mul hL)).mul hc).add
      (.const d)).mono (by rw [add_zero,mul_one]; exact mul_nonneg hc (by linarith))
  · intro y hy
    rw [gauge_side hy]
    simpa using hs y
  · gcongr
    calc
      _ ≤ halo q b x + L * τ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          ((sub_le_self _ (gauge_nonneg ..)).trans hτ) hL)
      _ = (accel b * τ + 1) * halo q b x := by unfold L; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (halo_pos ..).le

lemma walk_rise {f g : k.Plane → X} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g)
    (hr : 0 < r) {τ : ℝ} (small : r ≤ τ ∨ r ≤ 1 ∧ dial k r ≤ τ)
    (q : k.Plane) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (d : ℝ)
    (hs : ∀ y, dist (f y) (g y) ^ 2 ≤ c * halo q b y + d)
    (n : ℕ) :
    let G (i : ℝ) x := c * Real.exp (accel b * (i*τ)) * halo q b x + d
    (∀ x, dist (walk r n f x) (walk r n g x)^2 ≤ G n x) ∧
    ∀ {p w v}, Pool p r (walk r n f) w → Pool p r (walk r n g) v →
      ∀ x ∈ closedBall p r, dist (w x) (v x) ^ 2 ≤ G (n+1) x := by
  intro G
  let S (i : ℕ) := ∀ x, dist (walk r i f x) (walk r i g x)^2 ≤ G i x
  have aux (i) (h : S i) {p w v} (e : Pool p r (walk r i f) w)
      (j : Pool p r (walk r i g) v) x (hx : x ∈ closedBall p r) :
      dist (w x) (v x) ^ 2 ≤ G (i+1) x :=
    (e.rise hv (walk_lip hf hr i) j (walk_lip hg hr i) small q hb
      (mul_nonneg hc (Real.exp_pos _).le) _ h hx).trans_eq (by
        rw [mul_assoc c]; dsimp [G]
        rw [add_mul, one_mul, mul_add, Real.exp_add]; ring)
  suffices h : S n from ⟨h, aux n h⟩
  induction n with
  | zero => simp only [S,G,Nat.cast_zero,zero_mul,mul_zero,Real.exp_zero,mul_one]; exact hs
  | succ n ih =>
    intro x
    have cf := (walk_lip hf hr n).continuous
    have cg := (walk_lip hg hr n).continuous
    obtain ⟨_,e⟩ := pool x hr cf
    obtain ⟨_,j⟩ := pool x hr cg
    rw [walk_succ,walk_succ,← e.hopeq hr cf,← j.hopeq hr cg,Nat.cast_succ]
    exact aux n ih e j _ (mem_closedBall_self hr.le)

variable {a} {P : k.Plane → ℝ} (vine : GrowthWeight a P)
  {f : k.Plane → X} (hf : SupportedAction P 1 f)
  (hr : r ∈ Ioc 0 1)

include vine hf hr

@[expose] def driftSq (a T : ℝ) :=
  let L := accel (2*a+2)
  Real.exp a ^ 2 * (Real.exp (L*T) * L)

omit [Keel] [QuotientMetricLaws] [Comparison.{u}] vine hf hr hv in
lemma drift_nn (ha : 0 ≤ a) (T) : 0 ≤ driftSq a T :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (Real.exp_pos _).le (accel_nn (by linarith)))

lemma Pool.motion {n : ℕ} {w} (hw : Pool p r (walk r n f) w)
    {T : ℝ} (hn : (n+1)*dial k r ≤ T) (hx : x ∈ closedBall p r) :
    dist (w x) (f x) ^ 2 ≤ driftSq a T * P x ^ 2 * ((n+1)*dial k r) := by
  let c := (P x * Real.exp a)^2
  have hc : 0 ≤ c := sq_nonneg _
  let b := 2*a+2
  have hb : 0 ≤ b := by unfold b; linarith [vine.nn]
  have s y : dist (f y) (f x) ^ 2 ≤ c * halo x b y + (-c) := by
    rw [dist_comm]
    exact (hf.square vine one_pos x y).trans_eq (by dsimp [c,b]; ring)
  refine ((walk_rise hv hf.lip (g := fun _ => f x)
    (LipschitzWith.const _).locallyLipschitz hr.1 (.inr ⟨hr.2, le_rfl⟩)
    x hb hc _ s n).2 (v := fun _ => f x) hw
      (by rw [walk_const hr.1]; exact pool_const (f x)) x hx).trans ?_
  dsimp only
  rw [radialWeight_self,mul_one,← sub_eq_add_neg,← mul_sub_one]
  exact (mul_le_mul_of_nonneg_left (warming (accel_nn hb)
    (mul_nonneg (by positivity) (dial_pos k hr.1).le) hn) hc).trans_eq (by
      dsimp [driftSq, b, c]
      ring)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
