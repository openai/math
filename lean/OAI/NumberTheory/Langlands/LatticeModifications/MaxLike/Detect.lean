module

public import OAI.NumberTheory.Langlands.LatticeModifications.MaxLike
public import Mathlib.Probability.Distributions.Gaussian.Real
import OAI.MeasureTheory.Langlands.PiDensity

/-!
# Detection of drift switch

For small positive d, independent standard normals with means +d switching to -d
give probability ≥(1−o(1))·2d² that the partial sums peak right at the switch,
uniformly in length and switch time.

Paper 4 Oscillation Detection. We use MaxLike's total probability lower bound,
then compare windows on much longer experiments for uniformity, instead of Sparre Andersen.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.MaxLike

open MeasureTheory.Langlands
open _root_.MeasureTheory ProbabilityTheory Real Filter Finset
open scoped Topology ENNReal

variable {n : ℕ}

@[expose] public def accum (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i, if i.val < k then x i else 0

@[expose] public def wins (k : ℕ) : Set (Fin n → ℝ) :=
  {x | Peak (accum x) n k}

@[fun_prop]
public lemma measurable_accum : Measurable (accum (n := n)) := by
  refine Measurable.of_eval fun k => ?_
  unfold accum
  exact Finset.measurable_fun_sum _ fun i _ => by split_ifs <;> measurability

public lemma measurableSet_wins {k : ℕ} : MeasurableSet (wins (n := n) k) :=
  measurable_accum peak_meas

public lemma pairwiseDisjoint_wins :
    Pairwise fun k l => Disjoint (wins (n := n) k) (wins l) :=
  fun _ _ h => Set.disjoint_left.mpr fun _ hk hl => h (Peak.unique hk hl)

lemma accum_zero (x : Fin n → ℝ) : accum x 0 = 0 := by simp [accum]

lemma accum_n (x : Fin n → ℝ) : accum x n = ∑ i, x i := by simp [accum]

lemma accum_succ (x : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    accum x (k+1) = accum x k + x ⟨k,hk⟩ := by
  rw [← sub_eq_iff_eq_add', accum, accum, ← sum_sub_distrib, sum_eq_single (⟨k,hk⟩ : Fin n)]
  · simp
  · intro i _ h
    have : i.val ≠ k := fun e => h (Fin.ext e)
    simp only [show i.val < k+1 ↔ i.val < k by omega, sub_self]
  · simp

def means (d : ℝ) (k : ℕ) (i : Fin n) : ℝ := if i.val < k then d else -d

abbrev law (c : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i => gaussianReal (c i) 1

lemma translate (c c' : Fin n → ℝ) :
    MeasurePreserving (fun x i => x i + (c' i - c i)) (law c) (law c') := by
  refine measurePreserving_pi _ _ (f := fun i x => x + (c' i - c i)) (fun i => ⟨by fun_prop, ?_⟩)
  rw [gaussianReal_map_add_const]
  congr 1; ring

def score (d : ℝ) (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  2 * d * accum x k

@[fun_prop] lemma measurable_score (d : ℝ) : Measurable (score (n := n) d) := by
  unfold score; fun_prop

abbrev test (n : ℕ) (d : ℝ) (k : ℕ) := law (n := n) (means d k)

lemma density (d : ℝ) (k : ℕ) :
    (test n d 0).withDensity (fun x => ENNReal.ofReal (exp (score d x k))) = test n d k := by
  let f (i : Fin n) (y : ℝ) := ENNReal.ofReal (exp (2*d*(if i.val < k then y else 0)))
  have eq : (fun x : Fin n → ℝ => ENNReal.ofReal (exp (score d x k))) =
      (fun x => ∏ i, f i (x i)) := by
    funext x
    rw [score, accum, mul_sum, exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => exp_nonneg _)]
  rw [eq]
  have mf (i) : Measurable (f i) := by unfold f; split_ifs <;> fun_prop
  refine PiDensity.withDensity_prod _ mf (fun i => ?_)
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (mf i)]
  congr 1
  funext y
  simp only [Pi.mul_apply, gaussianPDF_def, gaussianPDFReal_def, means, Nat.not_lt_zero, ↓reduceIte,
    f, NNReal.coe_one]
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← exp_add]
  split_ifs <;> ring_nf

lemma mpInt {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B}
    {f : A → B} (h : MeasurePreserving f μ ν) {g : B → ℝ} (hg : Measurable g) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hg.aestronglyMeasurable]

lemma charge_marginal (d : ℝ) (k : ℕ) :
    ∫ x, charge (score d x) k ∂test n d k =
    ∫ x, charge (score d x) k ∂test n d n := by
  refine Eq.trans ?_ (mpInt (translate (n := n) (means d k) (means d n)) ((charge_meas (k := k)).comp (measurable_score d)))
  congr 1
  funext x
  refine charge_prefix fun j hj => ?_
  unfold score accum
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i.val < j
  · simp [h, means, h.trans_le hj]
  · simp [h]

lemma marginal (d : ℝ) (i : Fin n) :
    MeasurePreserving (Function.eval i) (test n d n) (gaussianReal d 1) := by
  simpa only [test, law, means, i.isLt, ite_true] using measurePreserving_eval
    (fun i : Fin n => gaussianReal (means d n i) 1) i

lemma cube_int (d : ℝ) : Integrable (fun x => |x| ^ 3) (gaussianReal d 1) :=
  (memLp_id_gaussianReal' _ (by simp)).integrable_norm_pow'

def C : ℝ :=
  ∫ x, |x| ^ 3 + |x+1| ^ 3 ∂gaussianReal 0 1

lemma cube_bound {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) :
    ∫ x, |x| ^ 3 ∂gaussianReal d 1 ≤ C := by
  have mp (t : ℝ) : MeasurePreserving (fun x => x+t) (gaussianReal 0 1) (gaussianReal t 1) :=
    ⟨by fun_prop, by rw [gaussianReal_map_add_const, zero_add]⟩
  have hi (t : ℝ) : Integrable (fun x => |x+t| ^ 3) (gaussianReal 0 1) :=
    ((mp t).integrable_comp (cube_int t).aestronglyMeasurable).mpr (cube_int t)
  rw [← mpInt (mp d) (g := fun x => |x| ^ 3) (by fun_prop)]
  refine integral_mono (hi d) ((cube_int 0).add (hi 1)) fun x => ?_
  dsimp
  rcases lt_or_ge (x+d) 0 with h | h
  · rw [abs_of_neg h]
    exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by linarith) (by linarith [neg_le_abs x]) _) (by positivity)
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ h (by linarith [le_abs_self (x+1)]) _)

def rate (ε d : ℝ) :=
  (1-ε)*2*d^2 - ε⁻¹ * ((2*d)^3 * C)

lemma total (n : ℕ) {d ε : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hε : 0 < ε) (hε' : ε ≤ 1) :
    1 + n * rate ε d ≤ ∑ k ∈ range (n+1), (test n d k).real (wins k) := by
  have hL (i : Fin n) : Integrable (fun x => x i) (test n d n) :=
    ((marginal d i).integrable_comp measurable_id.aestronglyMeasurable).mpr
      ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl)
  have L : (fun x : Fin n → ℝ => score d x n - score d x 0) = (fun x => 2*d*∑ i, x i) := by
    funext x; simp [score, accum_zero, accum_n]
  have M (k) (hk : k < n) :
      (fun x : Fin n → ℝ => |score d x (k+1)-score d x k|^3) =
      (fun x => (2*d)^3 * |x ⟨k,hk⟩|^3) := by
    funext x
    rw [score, score, accum_succ _ hk, ← mul_sub, add_sub_cancel_left, abs_mul,
      abs_of_pos (show 0 < 2*d by positivity), mul_pow]
  refine le_trans ?_ ((detection (test n d) n (score d) (measurable_score d) ?density
    (fun k _ => charge_marginal d k) ?hL ?hM hε hε').trans ?peak)
  · rw [L, integral_const_mul, integral_finsetSum _ (fun i _ => hL i)]
    have hE (i : Fin n) : ∫ x, x i ∂test n d n = d :=
      (mpInt (marginal d i) measurable_id).trans integral_id_gaussianReal
    simp only [hE, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      _ = 1 + ((1-ε)*(2*d*(n*d)) - ε⁻¹*∑ _k ∈ range n, (2*d)^3*C) := by
        simp only [sum_const, card_range, nsmul_eq_mul]; unfold rate; ring
      _ ≤ _ := by
        gcongr with k hk
        have h := mem_range.mp hk
        rw [M k h, integral_const_mul]
        gcongr
        exact (mpInt (marginal d ⟨k,h⟩) (g := fun y => |y|^3) (by fun_prop)).le.trans
          (cube_bound hd hd')
  case hL =>
    rw [L]
    exact (integrable_finsetSum _ fun i _ => hL i).const_mul _
  case hM =>
    intro k hk
    rw [M k hk]
    exact (((marginal d ⟨k,hk⟩).integrable_comp (cube_int d).aestronglyMeasurable).mpr
      (cube_int d)).const_mul _
  case peak =>
    apply le_of_eq
    refine sum_congr rfl fun k _ => congrArg _ ?_
    ext x
    simp only [wins, Set.mem_ofPred, Peak, score, mul_lt_mul_iff_right₀ (show 0<2*d by positivity),
      mul_le_mul_iff_right₀ (show 0<2*d by positivity)]
  case density =>
    intro k _ f hf hf'
    have hi : Integrable f (test n d k) :=
      (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf' x).1]; exact (hf' x).2)
    have hm : Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (exp (score d x k))) := by fun_prop
    rw [← density d k] at hi ⊢
    rw [integrable_withDensity_iff_integrable_smul' hm (by simp)] at hi
    rw [integral_withDensity_eq_integral_toReal_smul hm (by simp)]
    simp only [ENNReal.toReal_ofReal (exp_nonneg _), smul_eq_mul] at hi ⊢
    simp_rw [mul_comm (f _)]
    exact ⟨hi,trivial⟩

lemma window {k N : ℕ} (hk : k ≤ n) (b : ℕ) (hb : b+n ≤ N) (d : ℝ) :
    (test N d (b+k)).real (wins (b+k)) ≤ (test n d k).real (wins k) := by
  let j (i : Fin n) : Fin N := ⟨b+i.val, by omega⟩
  have inj : Function.Injective j := fun _ _ h =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  let f (x : Fin N → ℝ) (i : Fin n) := x (j i)
  have mp : MeasurePreserving f (test N d (b+k)) (test n d k) := by
    have eq (i) : means d (b+k) (j i) = means d k i := by simp [means, j]
    simpa only [f,test,law,eq] using PiDensity.marginal
      (fun i => gaussianReal (means d (b+k) i) 1) inj
  rw [← mp.measureReal_preimage measurableSet_wins.nullMeasurableSet]
  refine measureReal_mono fun x hx => ?_
  change Peak (accum (f x)) n k
  have e (l) (hl : l ≤ n) : accum (f x) l = accum x (b+l) - accum x b := by
    induction l with
    | zero => simp [accum_zero]
    | succ l ih =>
      rw [accum_succ _ hl, ih (by omega), ← Nat.add_assoc, accum_succ _ (by omega)]
      simp only [f, j]
      ring
  refine ⟨hk, fun l hl => ?_, fun l hl => ?_⟩
  · rw [e _ (hl.le.trans hk), e _ hk]
    exact sub_lt_sub_right (hx.2.1 _ (by omega)) _
  · rw [e _ hl, e _ hk]
    gcongr
    exact hx.2.2 _ (by omega)

lemma individual {d ε : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hε : 0 < ε) (hε' : ε ≤ 1)
    {k : ℕ} (hk : k ≤ n) :
    rate ε d ≤ (test n d k).real (wins k) := by
  let p := (test n d k).real (wins k)
  change _ ≤ p
  by_contra! hp
  obtain ⟨m, hm⟩ := exists_nat_gt ((n - n * rate ε d) / (rate ε d - p))
  rw [div_lt_iff₀ (by linarith)] at hm
  let f i := (test (n+m) d i).real (wins i)
  have bound : 1 + ↑(n+m) * rate ε d ≤ k + m*p + ↑(n+1-k) := calc
    _ ≤ ∑ i ∈ range (n+m+1), f i := total _ hd hd' hε hε'
    _ ≤ _ := by
      rw [show n+m+1 = k+m+(n+1-k) by omega, sum_range_add, sum_range_add]
      have aux (s l) : ∑ i ∈ range l, f (s+i) ≤ (l:ℝ) := by
        simpa using sum_le_sum (s := range l) (fun i _ => show f (s+i) ≤ 1 from measureReal_le_one)
      refine add_le_add (add_le_add (by simpa using aux 0 k) ?_) (aux _ _)
      rw [← nsmul_eq_mul, ← card_range m, ← sum_const]
      simp only [card_range]
      refine sum_le_sum fun i hi => ?_
      rw [Nat.add_comm]
      exact window hk i (by have := mem_range.mp hi; omega) d
  rw [Nat.cast_sub (by omega)] at bound
  push_cast at bound
  linarith

lemma improve {d : ℝ} (k : ℕ) (c : Fin n → ℝ)
    (hc : ∀ i, if i.val < k then d ≤ c i else c i ≤ -d) :
    (test n d k).real (wins k) ≤ (law c).real (wins k) := by
  have mp := translate (means d k) c
  rw [← mp.measureReal_preimage measurableSet_wins.nullMeasurableSet]
  refine measureReal_mono fun x hx => ?_
  let y i := x i + (c i - means d k i)
  change Peak (accum y) n k
  have h (l) : accum y l - accum x l ≤ accum y k - accum x k := by
    rw [accum, accum, accum, accum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have := hc i
    simp only [y, means]
    split_ifs at * <;> linarith
  exact ⟨hx.1, fun l hl => by linarith [h l, hx.2.1 l hl],
    fun l hl => by linarith [h l, hx.2.2 l hl]⟩

public lemma detect (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ n k : ℕ, k ≤ n → ∀ c : Fin n → ℝ,
      (∀ i, if i.val < k then d ≤ c i else c i ≤ -d) →
      (1-ε)*2*d^2 ≤ (Measure.pi fun i => gaussianReal (c i) 1).real (wins k) := by
  let a := min (ε/2) 1
  have ha : 0 < a := by unfold a; positivity
  have small : ∀ᶠ d in 𝓝[>] (0 : ℝ), a⁻¹ * (8*d*C) < ε := by
    have h : Continuous (fun d => a⁻¹ * (8*d*C)) := by fun_prop
    exact (h.continuousWithinAt).eventually (gt_mem_nhds (by simpa))
  filter_upwards [small, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with d hd (hd0 : 0 < d) (hd1 : d < 1)
  intro n k hk c hc
  refine le_trans ?_ ((individual hd0 hd1.le ha (min_le_right ..) hk).trans (improve k c hc))
  have ha' : a ≤ ε / 2 := min_le_left ..
  unfold rate
  linarith [mul_le_mul_of_nonneg_right hd.le (sq_nonneg d),
    mul_le_mul_of_nonneg_right ha' (sq_nonneg d)]

end OAI.NumberTheory.Langlands.LatticeModifications.MaxLike
