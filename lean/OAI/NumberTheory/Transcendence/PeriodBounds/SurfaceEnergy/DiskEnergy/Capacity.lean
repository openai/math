module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.SignedDistance

/-!
# Capacities; cost of distance; binary data; an increment inequality

The signed distance estimates give the scalar inequalities used in the
comparison with a flat.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

variable {ι : Type} {P : ι → Port S}

-- Reciprocity for the signed distance.
section
variable [Fintype ι]

theorem FluxLaws.dot (w : FluxLaws P) (a b : ι → ℝ) :
    a ⬝ᵥ influx P b = b ⬝ᵥ influx P a := by
  simpa [dotProduct,tsum_fintype] using w.reciprocity a b

theorem FluxLaws.eqn (w : FluxLaws P) (a : ι → ℝ) :
    fee P a = -(a ⬝ᵥ influx P a) / 2 := by
  simpa [dotProduct,tsum_fintype] using w.value a

theorem FluxLaws.scale (w : FluxLaws P) (r : ℝ) (a : ι → ℝ) :
    fee P (r • a) = r^2 * fee P a := by
  rw [w.eqn,w.eqn,w.smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

lemma FluxLaws.row_zero (w : FluxLaws P) (a : ι → ℝ) :
    (∑ j, influx P a j) = 0 := by simpa [tsum_fintype] using w.balance a

variable [DecidableEq ι]

theorem FluxLaws.weigh (w : FluxLaws P) (i : ι) (a : ι → ℝ) :
    influx P a i = ∑ j ∈ Finset.univ.erase i, influx P (Pi.single i 1) j * (a j - a i) := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  simp only [sub_self,mul_zero,sub_zero,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  rw [w.row_zero, zero_mul, sub_zero, ← dotProduct, dotProduct_comm, w.dot a, single_dotProduct,
    one_mul]

theorem FluxLaws.capacity (w : FluxLaws P) (i : ι) :
    ∑ j ∈ Finset.univ.erase i, influx P (Pi.single i 1) j = -influx P (Pi.single i 1) i := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),w.row_zero,zero_sub]

/-- Increment by a single-site change, evaluated edgewise. -/
theorem FluxLaws.increment (w : FluxLaws P) (i : ι) {a b : ι → ℝ}
    (h : ∀ j, j ≠ i → b j = a j) :
    fee P b - fee P a = ∑ j ∈ Finset.univ.erase i,
      influx P (Pi.single i 1) j * ((b i - a j)^2 - (a i - a j)^2) / 2 := by
  calc
    _ = -( (b-a) ⬝ᵥ influx P b + (b-a) ⬝ᵥ influx P a ) / 2 := by
      rw [w.eqn,w.eqn,sub_dotProduct,sub_dotProduct,w.dot b a]
      ring
    _ = _ := by
      rw [show b-a = Pi.single i (b i - a i) from ?_,single_dotProduct,single_dotProduct,
        w.weigh i b,w.weigh i a]
      · rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_neg_distrib,
          Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [h j (Finset.mem_erase.mp hj).1]
        ring
      · ext j
        rw [Pi.sub_apply, Pi.single_apply]
        split
        · congr 2
        · rw [h _ ‹_›, sub_self]

end

variable [IsSurface S] [CompactSpace S] [Fresh] [MeromorphicJets.ImmersionExistence]

omit [Fresh] in
lemma Legal.edge_nonneg [Finite ι] [DecidableEq ι] (hp : Legal P) {i j : ι} (hne : j ≠ i) :
    0 ≤ influx P (Pi.single i 1) j := by
  have h := hp.filled (Pi.single i (1 : ℝ))
  obtain ⟨w,hw,hb⟩ := hp.buffer
  have width := hb.width hw j
  rw [rim_influx hp h width]
  refine mul_nonneg (by positivity) (integral_nonneg fun z => ?_)
  rw [Pi.single_apply, ite_eq_right hne, sub_zero]
  rw [Pi.zero_apply, ← dist_self (0 : ℝ)]
  refine Filled.compare (filled_const 0) hp (filled_const 0) h (fun k => ?_) _
    (width.read_bay le_rfl z)
  simp only [dist_self, Pi.single_apply]
  split <;> norm_num

omit [MeromorphicJets.ImmersionExistence] in
theorem Legal.capacity_bound [Finite ι] [DecidableEq ι] (hp : Legal P)
    {i : ι} {w : ℝ} (hw : Width P i w) :
    -influx P (Pi.single i 1) i ≤ 2 * Real.pi / w := by
  have h := hp.filled (Pi.single i (1 : ℝ))
  refine (neg_le_abs _).trans (((Fresh.scalar hp).bound h hw (M := 1) ?_).trans (by rw [mul_one]))
  intro z
  rw [Pi.single_eq_same, ← Real.dist_eq]
  refine (filled_const 1).dist_le hp h (fun k => ?_) _ (hw.read_bay le_rfl z)
  rw [Pi.single_apply, Real.dist_eq]
  split <;> norm_num

variable {X : Type*} [MetricSpace X] [Space X] [WSpace X]
  [CompleteSpace X] [DiskSpace X] [PureSpace X]

/-- Taking distance to a fixed point does not increase the fee. -/
theorem fee_dist_le [Finite ι] (hp : Legal P) (a : ι → X) (x : X) :
    fee P (fun i => dist (a i) x) ≤ fee P a := by
  have : Nonempty X := ⟨x⟩
  let := Fintype.ofFinite ι
  suffices h : ∀ n : ℕ, (1 - (1/2)^n) * fee P (fun i => dist (a i) x) ≤ fee P a by
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
    simpa using le_of_tendsto ((t.const_sub 1).mul_const _) (Eventually.of_forall h)
  have := Fresh.pure
  intro n
  induction n generalizing a with
  | zero => simpa using (hp.rates X).nonneg a
  | succ n ih =>
    let t : I := ⟨1/2,by constructor <;> norm_num⟩
    specialize ih (fun i => chord (a i) x t)
    have k := hp.paired a (fun _ => x) (fun _ => t)
    rw [(hp.rates X).const,
      show (1 - 2 * (t:ℝ)) = 0 by norm_num [t],
      show (fun i => chord x (a i) t) = fun i => chord (a i) x t from funext fun i => by
        rw [← chord_symm, show σ t = t from Subtype.ext (by norm_num [t])]] at k
    simp only [zero_mul, (hp.rates ℝ).const] at k
    rw [show (fun i => dist (chord (a i) x t) x) = (1/2:ℝ) • (fun i => dist (a i) x)
      from funext fun i => by norm_num [dist_chord_right,t],
      (Fresh.scalar hp).scale] at ih
    rw [pow_succ]
    linear_combination k + 2 * ih

variable [Fintype ι] [DecidableEq ι]

/-- Off-site mixed differences. -/
lemma Legal.box_edge (hp : Legal P) (i : ι) {a b c d : ι → X}
    (h : ∀ j, j ≠ i → b j = a j) (g : ∀ j, j ≠ i → d j = c j)
    (l : c i = a i) (r : d i = b i) :
    fee P b - fee P a - (fee P d - fee P c) ≤
      dist (a i) (b i) * ∑ j ∈ Finset.univ.erase i, influx P (Pi.single i 1) j * dist (a j) (c j) := by
  have : Nonempty X := ⟨a i⟩
  have k := hp.plank (a := a) (b := b) (c := c) (d := d)
    (v := Pi.single i (dist (a i) (b i))) (e := fun j => dist (a j) (c j)) fun j => by
      rw [Pi.single_apply]
      split
      · subst j
        rw [l,r]
        constructor <;> simp
      · rw [h _ ‹_›,g _ ‹_›]
        constructor <;> simp
  rw [single_dotProduct,(Fresh.scalar hp).weigh i] at k
  simp only [l,dist_self,sub_zero] at k
  linarith

open Function

theorem fee_one_lower (hp : Legal P) (i : ι) (x y : X) :
    -influx P (Pi.single i 1) i * dist y x ^ 2 / 2 ≤
      fee P (update (fun _ => x) i y) := by
  refine le_trans (le_of_eq ?_) (fee_dist_le hp _ x)
  rw [show (fun j => dist (update (fun _ => x) i y j) x) =
        dist y x • (Pi.single i 1 : ι → ℝ) from ?_,
      (Fresh.scalar hp).scale, (Fresh.scalar hp).eqn, single_dotProduct]
  · ring
  · ext; simp [update,Pi.single_apply]; split <;> simp

theorem fee_one (hp : Legal P) (i : ι) (x y : X) :
    fee P (update (fun _ => x) i y) =
      -influx P (Pi.single i 1) i * dist y x ^ 2 / 2 := by
  have : Nonempty X := ⟨x⟩
  refine le_antisymm ?_ (fee_one_lower hp i x y)
  have k := hp.box_edge i
    (a := fun _ => x) (b := update (fun _ => x) i y)
    (c := update (fun _ => y) i x) (d := fun _ => y)
    (fun j hj => update_of_ne hj _ _) (fun j hj => by rw [update_of_ne hj])
    (by simp) (by simp)
  rw [(hp.rates X).const,(hp.rates X).const,
    Finset.sum_congr rfl (g := fun j => influx P (Pi.single i 1) j * dist x y)
      (fun j hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1]),
    ← Finset.sum_mul,(Fresh.scalar hp).capacity,update_self] at k
  rw [dist_comm y x]
  linear_combination k + fee_one_lower hp i y x

theorem fee_increment (hp : Legal P) (i : ι) {a b : ι → X}
    (h : ∀ j, j ≠ i → b j = a j) (z : X) :
    fee P b - fee P a ≤ ∑ j ∈ Finset.univ.erase i, influx P (Pi.single i 1) j *
      (dist (a i) (b i) * dist (a j) z + (dist (b i) z ^ 2 - dist (a i) z ^ 2)/2) := by
  have k := hp.box_edge i h
    (c := update (fun _ => z) i (a i)) (d := update (fun _ => z) i (b i))
    (fun j hj => by simp [hj]) (by simp) (by simp)
  rw [fee_one hp,fee_one hp, sub_le_iff_le_add, ← (Fresh.scalar hp).capacity] at k
  refine k.trans ?_
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul, Finset.sum_div,Finset.sum_div,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [update_of_ne (Finset.mem_erase.mp hj).1]
  exact le_of_eq (by ring)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
