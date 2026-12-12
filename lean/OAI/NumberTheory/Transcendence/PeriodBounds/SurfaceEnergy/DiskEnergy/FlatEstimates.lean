module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.Capacity

/-!
# Comparison with a flat

For §C. We need only uniform capacity bounds. Use mixed
increments to avoid the normal-limit issue in varying conformal
domains. Compare a site change to a binary configuration whose
other sites are at a common point z. The estimate becomes tight
in the Euclidean model when z goes to infinity in the direction
of the change.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

variable {ι d : Type} [Fintype d]

local notation "E" => EuclideanSpace ℝ d

-- Routine Euclidean calculation related to Busemann estimates.
private lemma far (a b c : E) (t : ℝ) {z : E} (hz : z = t • (b-a)) :
    t * (dist a b * dist c z + (dist b z ^ 2 - dist a z ^ 2) / 2 -
      (dist b c ^ 2 - dist a c ^ 2) / 2) ≤ ‖c‖^2 / 2 := by
  have : t * (dist b z ^ 2 - dist a z ^ 2 - (dist b c ^ 2 - dist a c ^ 2)) =
      ‖c‖ ^ 2 - dist c z ^ 2 - t^2 * dist a b ^ 2 := by
    simp only [EuclideanSpace.dist_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hz, Real.dist_eq]
    ring
  linear_combination this / 2 + sq_nonneg (t * dist a b - dist c z) / 2

namespace Glint

variable {P : ι → Port S}

def price (P : ι → Port S) (a : ι → E) : ℝ := ∑ j, fee P (fun i => a i j)

section
variable [IsSurface S] [CompactSpace S] [Fresh] [MeromorphicJets.ImmersionExistence]
  [Fintype ι] [DecidableEq ι]

omit [MeromorphicJets.ImmersionExistence] in
lemma price_add (hp : Legal P) (i : ι) {a b : ι → E} (h : ∀ j, j ≠ i → b j = a j) :
    price P b - price P a =
    ∑ j ∈ Finset.univ.erase i, influx P (Pi.single i 1) j *
      ((dist (b i) (a j) ^ 2 - dist (a i) (a j) ^ 2) / 2) := by
  rw [price,price,← Finset.sum_sub_distrib]
  conv_lhs => enter [2,l]; rw [(Fresh.scalar hp).increment i (by intros; rw [h _ ‹_›])]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, EuclideanSpace.dist_sq_eq,
    Real.dist_eq,sq_abs,mul_div_assoc]

variable {X : Type*} [MetricSpace X] [Space X] [WSpace X]
  [CompleteSpace X] [DiskSpace X] [PureSpace X]

lemma edge (hp : Legal P) (i : ι) {a b : ι → E} {x y : ι → X}
    (h : ∀ j, j ≠ i → b j = a j)
    (g : ∀ j, j ≠ i → y j = x j)
    {C : ℝ} (hC : -influx P (Pi.single i 1) i ≤ C) {R : ℝ} (hR : 0 ≤ R)
    {z : X} (le : ∀ j, dist (x i) (y i) * dist (x j) z +
      (dist (y i) z ^ 2 - dist (x i) z ^ 2) / 2 -
      (dist (b i) (a j) ^ 2 - dist (a i) (a j) ^ 2) / 2 ≤ R) :
    fee P y - price P b - (fee P x - price P a) ≤ C * R := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC hR)
  rw [sub_sub_sub_comm, price_add hp i h, ← (Fresh.scalar hp).capacity, Finset.sum_mul]
  refine (sub_le_sub_right (fee_increment hp i g z) _).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (le j) (hp.edge_nonneg (Finset.mem_erase.mp hj).1)

end

variable {K : Type*} {l : Filter K}
  {X : K → Type*} [∀ k, MetricSpace (X k)]
  {F : ∀ k, EuclideanSpace ℝ d → X k}
  (hf : ∀ a b, Tendsto (fun k => dist (F k a) (F k b)) l (𝓝 (dist a b)))

def Reads (l : Filter K) (F : ∀ k, E → X k) (a : E) (x : ∀ k, X k) : Prop :=
  Tendsto (fun k => dist (x k) (F k a)) l (𝓝 0)

omit [Fintype d] in
lemma center (a : E) : Reads l F a (fun k => F k a) := by simp [Reads]; exact tendsto_const_nhds

include hf

lemma gap {a b : E} {x y : ∀ k, X k} (hx : Reads l F a x) (hy : Reads l F b y) :
    Tendsto (fun k => dist (x k) (y k)) l (𝓝 (dist a b)) := by
  refine (hf a b).congr_dist ?_
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun k => (dist_comm ..).trans_le (dist_dist_dist_le ..)) ?_
  simpa using Tendsto.add hx hy

variable [Fresh] [MeromorphicJets.ImmersionExistence] [Finite ι] [DecidableEq ι]
  [∀ k, WSpace (X k)] [∀ k, Space (X k)] [∀ k, CompleteSpace (X k)]
  [∀ k, DiskSpace (X k)] [∀ k, PureSpace (X k)]
  {U : K → Type} [∀ k, TopologicalSpace (U k)] [∀ k, ChartedSpace ℂ (U k)]
  [∀ k, IsSurface (U k)] [∀ k, CompactSpace (U k)]
  {Q : ∀ k, ι → Port (U k)} (hq : ∀ k, Legal (Q k))
  {C : ℝ} (hc : ∀ k i, -influx (Q k) (Pi.single i 1) i ≤ C)

include hq hc

lemma sparkle (i : ι) {a b : ι → E} {x y : ∀ k, ι → X k}
    (hx : ∀ j, Reads l F (a j) (fun k => x k j)) (hy : ∀ j, Reads l F (b j) (fun k => y k j))
    (h : ∀ j, j ≠ i → b j = a j)
    (g : ∀ k j, j ≠ i → y k j = x k j)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in l, fee (Q k) (y k) - price (Q k) b - (fee (Q k) (x k) - price (Q k) a) < ε := by
  let := Fintype.ofFinite ι
  obtain ⟨R,hR,small⟩ : ∃ R : ℝ, 0 < R ∧ C * R < ε :=
    (eventually_mem_nhdsWithin.and
      (((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) tendsto_id).const_mul C).eventually
        (gt_mem_nhds (show C * 0 < ε by simpa using he)))).exists
  obtain ⟨t,ht,large⟩ : ∃ t : ℝ, 0 < t ∧ ∀ j, ‖a j‖^2 / 2 < t * R :=
    ((eventually_gt_atTop 0).and (eventually_all.mpr fun j =>
      (eventually_gt_atTop (‖a j‖^2 / 2 / R)).mono fun _ => (div_lt_iff₀ hR).mp)).exists
  let z := t • (b i - a i)
  refine Eventually.mono ?_ (fun k le =>
    (edge (hq k) i h (g k) (hc k i) hR.le (z := F k z) le).trans_lt small)
  refine eventually_all.mpr fun j =>
    ((((gap hf (hx i) (hy i)).mul (gap hf (hx j) (center z))).add
      ((((gap hf (hy i) (center z)).pow 2).sub ((gap hf (hx i) (center z)).pow 2)).div_const 2)).sub_const
      ((dist (b i) (a j)^2 - dist (a i) (a j)^2)/2)).eventually
      (ge_mem_nhds ((mul_lt_mul_iff_right₀ ht).mp
        ((far _ _ _ t rfl).trans_lt (large j))))

/-- Comparison with a flat for uniformly bounded capacities. -/
theorem twinkle {b : ι → E} {y : ∀ k, ι → X k}
    (hy : ∀ j, Reads l F (b j) (fun k => y k j)) :
    Tendsto (fun k => fee (Q k) (y k) - price (Q k) b) l (𝓝 0) := by
  let := Fintype.ofFinite ι
  suffices aux : ∀ s : Finset ι, (∀ j ∉ s, b j = 0 ∧ ∀ k, y k j = F k 0) →
      Tendsto (fun k => fee (Q k) (y k) - price (Q k) b) l (𝓝 0) from aux Finset.univ (by simp)
  intro s
  induction s using Finset.induction_on generalizing b y with
  | empty =>
    simp only [Finset.notMem_empty, not_false_eq_true, true_implies]
    intro h
    have := Fresh.pure
    refine tendsto_const_nhds.congr (fun k => ?_)
    have : Nonempty (X k) := ⟨F k 0⟩
    rw [show y k = fun _ => F k 0 from funext fun j => (h j).2 k,
      show b = fun _ => 0 from funext fun j => (h j).1]
    simp only [price, ((hq k).rates _).const, Finset.sum_const_zero, sub_self]
  | @insert i s _ ih =>
    intro out
    let a j := if j = i then 0 else b j
    let x k j := if j = i then F k 0 else y k j
    have hx (j) : Reads l F (a j) (fun k => x k j) := by
      by_cases e : j = i
      · simpa [a,x,e] using (center (l := l) (F := F) 0)
      · simpa [a,x,e] using hy j
    specialize ih hx fun j hj => by
      by_cases e : j = i
      · simp [a,x,e]
      simpa [a,x,e] using out j (by simp [e,hj])
    refine ih.congr_dist (Metric.tendsto_nhds.mpr (fun ε he => ?_))
    filter_upwards [
      sparkle hf hq hc i hx hy (fun j hj => by simp [a,hj]) (fun k j hj => by simp [x,hj]) he,
      sparkle hf hq hc i hy hx (fun j hj => by simp [a,hj]) (fun k j hj => by simp [x,hj]) he
    ] with k p q
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg, Real.dist_eq, abs_lt]
    exact ⟨by linarith, q⟩

end Glint

theorem FlatCostComparison.of_prerequisites.{u,v} [Fresh] [MeromorphicJets.ImmersionExistence] : FlatCostComparison.{u,v} where
  compare hq := by
    intro w hw _ _ _ _ _ _ _ _ hf b a ha
    classical
    exact Glint.twinkle hf hq (fun k i => (hq k).capacity_bound (hw k i)) ha

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
