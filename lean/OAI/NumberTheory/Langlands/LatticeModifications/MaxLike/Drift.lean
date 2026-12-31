module

public import OAI.NumberTheory.Langlands.LatticeModifications.MaxLike
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Detecting a drift change in unit Gaussian noise

For Paper 4 `rates:lower`. See MaxLike. We prove a non-asymptotic
success bound for the change-point detector via likelihood increments,
rather than using fluctuation theory.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MaxLike

open MeasureTheory Real ProbabilityTheory
open scoped ENNReal

lemma pi_density {ι : Type*} {α : ι → Type*} [Fintype ι]
    [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] (w : ∀ i, α i → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hi : ∀ i, Integrable (w i) (μ i))
    (h : ∀ i, ν i = (μ i).withDensity (fun x => .ofReal (w i x))) :
    Measure.pi ν =
      (Measure.pi μ).withDensity (fun x => .ofReal (∏ i, w i (x i))) := by
  apply Measure.pi_eq
  intro s hs
  have hs' := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hs', ← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod_dep hi).restrict
    (.of_forall fun _ => Finset.prod_nonneg (fun _ _ => hw _ _)),
    Measure.restrict_pi_pi, integral_fintype_prod_eq_prod w, ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [h, withDensity_apply _ (hs i)]
    exact ofReal_integral_eq_lintegral_ofReal (hi i).restrict (.of_forall (hw i))
  · exact fun i _ => integral_nonneg (hw i)

lemma gaussian_density (d : ℝ) :
    gaussianReal d 1 =
      (gaussianReal (-d) 1).withDensity (fun x => .ofReal (exp (2*d*x))) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    gaussianReal_of_var_ne_zero _ one_ne_zero, ← withDensity_mul]
  · congr 1
    funext x
    simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
    rw [← ENNReal.ofReal_mul' (exp_pos _).le, mul_assoc _ (exp _) (exp _), ← exp_add]
    push_cast
    ring_nf
  · fun_prop
  · fun_prop

variable {n : ℕ}

def walk (x : Fin n → ℝ) (k : ℕ) := ∑ i, if i.val < k then x i else 0

@[fun_prop] lemma measurable_walk : Measurable (@walk n) :=
  Measurable.of_eval (fun _ => Finset.measurable_sum _ fun i _ => by
    split <;> fun_prop)

lemma walk_zero (x : Fin n → ℝ) : walk x 0 = 0 := by simp [walk]

lemma walk_top (x : Fin n → ℝ) : walk x n = ∑ i, x i := by simp [walk]

lemma walk_step (x : Fin n → ℝ) {k} (hk : k < n) :
    walk x (k+1) - walk x k = x ⟨k, hk⟩ := by
  rw [walk, walk, ← Finset.sum_sub_distrib, Finset.sum_eq_single (⟨k,hk⟩ : Fin n)]
  · simp
  · intro i _ hi
    have : i.val ≠ k := fun e => hi (Fin.ext e)
    simp only [show i.val < k+1 ↔ i.val < k by omega, sub_self]
  · simp

def drift (n : ℕ) (d : ℝ) (k : ℕ) (i : Fin n) :=
  if i.val < k then d else -d

abbrev walkLaw (n : ℕ) (d : ℝ) (k : ℕ) :=
  Measure.pi fun i => gaussianReal (drift n d k i) 1

lemma walkLaw_density (n : ℕ) (d : ℝ) (k : ℕ) :
    Integrable (fun x => exp (2*d*walk x k)) (walkLaw n d 0) ∧
    walkLaw n d k = (walkLaw n d 0).withDensity (fun x => .ofReal (exp (2*d*walk x k))) := by
  simp only [walk, Finset.mul_sum, exp_sum]
  let w (i : Fin n) (x : ℝ) := exp (2*d*(if i.val < k then x else 0))
  have hi i : Integrable (w i) (gaussianReal (drift n d 0 i) 1) := by
    by_cases h : i.val < k
    · simp only [w, h, ↓reduceIte]
      exact integrable_exp_mul_gaussianReal _
    · simp [w,h]
  refine ⟨Integrable.fintype_prod_dep hi, pi_density _ _ w (fun _ _ => (exp_pos _).le) hi ?_⟩
  intro i
  by_cases h : i.val < k
  · simp [drift,w,h]
    exact gaussian_density d
  · simp [drift,w,h]

lemma pi_gaussian_shift {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    MeasurePreserving (fun x i => x i + (b i - a i))
      (Measure.pi fun i => gaussianReal (a i) 1)
      (Measure.pi fun i => gaussianReal (b i) 1) := by
  refine measurePreserving_pi _ _ (f := fun i x => x + (b i - a i)) fun i => ⟨by fun_prop, ?_⟩
  rw [gaussianReal_map_add_const, add_sub_cancel]

def thirdMoment (d : ℝ) := ∫ x : ℝ, |x|^3 ∂gaussianReal d 1

lemma cube_int (d : ℝ) : Integrable (fun x : ℝ => |x|^3) (gaussianReal d 1) := by
  apply MemLp.integrable_norm_pow (f := id) _ (by decide)
  simpa using memLp_id_gaussianReal (μ := d) (v := 1) 3

lemma third_bound {d : ℝ} (hd : |d| ≤ 1) :
    thirdMoment d ≤ 8 * (thirdMoment 0 + 1) := by
  have hm := gaussianReal_map_add_const (μ := 0) (v := 1) d
  rw [zero_add] at hm
  have hi := cube_int d
  rw [← hm] at hi
  unfold thirdMoment
  rw [← hm, integral_map (by fun_prop) (by fun_prop)]
  have hi' := cube_int 0
  rw [show (1 : ℝ) = ∫ _x : ℝ, (1 : ℝ) ∂gaussianReal 0 1 by simp,
    ← integral_add hi' (integrable_const 1), ← integral_const_mul]
  refine integral_mono (hi.comp_measurable (by fun_prop))
    ((hi'.add (integrable_const _)).const_mul _) fun x => ?_
  change |x+d|^3 ≤ 8 * (|x|^3+1)
  have hx := abs_add_le x d
  rcases le_total |x| 1 with hx'|hx'
  · refine le_trans (pow_le_pow_left₀ (abs_nonneg _) (show |x+d| ≤ 2 by linarith) _) ?_
    linarith [pow_nonneg (abs_nonneg x) 3]
  · refine le_trans (pow_le_pow_left₀ (abs_nonneg _) (show |x+d| ≤ 2*|x| by linarith) _) ?_
    rw [mul_pow]; linarith

def success (n : ℕ) (d : ℝ) (k : ℕ) :=
  (walkLaw n d k).real {x | Peak (walk x) n k}

/-- Gain per step at tolerance ε. -/
def gain (ε d : ℝ) := (1-ε)*2*d^2 - ε⁻¹*(2*d)^3*thirdMoment d

lemma success_sum {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) (hε' : ε ≤ 1) (n : ℕ) :
    1 + gain ε d * n ≤ ∑ k ∈ Finset.range (n+1), success n d k := by
  have h2d : 0 < 2*d := by positivity
  let V (x : Fin n → ℝ) k := 2*d*walk x k
  have hvk k : Measurable (fun x => V x k) :=
    measurable_const.mul ((measurable_pi_apply _).comp measurable_walk)
  have hv : Measurable V := Measurable.of_eval hvk
  let μ := walkLaw n d
  have hi (i : Fin n) : Integrable (fun x => x i) (μ n) := by
    refine integrable_comp_eval (f := id) ?_
    rw [← memLp_one_iff_integrable]
    exact_mod_cast memLp_id_gaussianReal (μ := drift n d n i) (v := 1) 1
  have step (k : ℕ) (hk : k < n) (x) :
      |V x (k+1)-V x k|^3 = (2*d)^3 * |x ⟨k,hk⟩|^3 := by
    unfold V
    rw [← mul_sub, walk_step _ hk, abs_mul, abs_of_pos h2d, mul_pow]
  refine le_trans ?_ (le_trans (detection μ n V hv ?_ ?_ ?_ ?_ hε hε') ?_)
  · have mean (i : Fin n) : ∫ x, x i ∂(μ n) = d := by
      rw [integral_eval, integral_id_gaussianReal]
      simp [drift]
    have sum (k : ℕ) (hk : k ∈ Finset.range n) :
        ∫ x, |V x (k+1)-V x k|^3 ∂(μ n) = (2*d)^3 * thirdMoment d := by
      simp only [step k (Finset.mem_range.mp hk)]
      rw [integral_const_mul, integral_comp_eval (f := fun x => |x|^3) (by fun_prop)]
      simp [drift, Finset.mem_range.mp hk, thirdMoment]
    rw [Finset.sum_congr rfl sum]
    simp only [V, walk_top, walk_zero, mul_zero, sub_zero]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
    simp only [mean, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin, gain]
    exact le_of_eq (by ring)
  · intro k _ f hf hbound
    have den := walkLaw_density n d k
    refine ⟨den.1.bdd_mul (c := 1) hf.aestronglyMeasurable
      (.of_forall fun x => by rw [norm_of_nonneg (hbound x).1]; exact (hbound x).2), ?_⟩
    dsimp [μ]
    rw [den.2, integral_withDensity_eq_integral_toReal_smul
      (hvk k).exp.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp [smul_eq_mul, exp_nonneg, mul_comm]
  · intro k hk
    let σ (x : Fin n → ℝ) i := x i + (drift n d k i - drift n d n i)
    have hp : MeasurePreserving σ (μ n) (μ k) := pi_gaussian_shift _ _
    have ch : Measurable (fun x => charge (V x) k) := charge_meas.comp hv
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
      ch.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun x => charge_prefix (fun j hj => ?_))
    simp only [V, walk, σ]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    split
    · rename_i h
      simp [drift, h.trans_le hj]
    · rfl
  · simp only [V, walk_top, walk_zero, mul_zero, sub_zero]
    exact (integrable_finsetSum _ (fun i _ => hi i)).const_mul _
  · intro k hk
    simp only [step k hk]
    exact (integrable_comp_eval (f := fun x => |x|^3) (cube_int _)).const_mul _
  · simp [success, μ, Peak, V, mul_lt_mul_iff_right₀ h2d, mul_le_mul_iff_right₀ h2d]

lemma success_sublist {k : ℕ} (hk : k ≤ n) (d : ℝ) {a N : ℕ} (ha : a+n ≤ N) :
    success N d (a+k) ≤ success n d k := by
  let g : Fin n → Fin N := fun i => ⟨a+i.val, by omega⟩
  have hg : Function.Injective g := fun _ _ e =>
    Fin.ext (Nat.add_left_cancel <| congrArg Fin.val e)
  have hp : MeasurePreserving (fun x i => x (g i)) (walkLaw N d (a+k)) (walkLaw n d k) := by
    have ind : iIndepFun (fun i x => x i) (walkLaw N d (a+k)) :=
      iIndepFun_pi (X := fun _ x => x) (fun _ => aemeasurable_id)
    refine ⟨by fun_prop, ((ind.precomp hg).map_fun_eq_pi_map (fun _ =>
      (measurable_pi_apply _).aemeasurable)).trans ?_⟩
    unfold walkLaw
    congr 1
    funext i
    exact (measurePreserving_eval _ (g i)).map_eq.trans (by simp [drift,g])
  have walk' (x : Fin N → ℝ) i (hi : i ≤ n) :
      walk (fun j => x (g j)) i = walk x (a+i) - walk x a := by
    induction i with
    | zero => simp [walk_zero]
    | succ i ih =>
      rw [← Nat.add_assoc]
      have e := walk_step (fun j => x (g j)) (show i < n by omega)
      dsimp [g] at *
      linarith [walk_step x (show a+i < N by omega), ih (by omega)]
  have meas : MeasurableSet {x : Fin n → ℝ | Peak (walk x) n k} := measurable_walk peak_meas
  rw [success, success, ← hp.measureReal_preimage meas.nullMeasurableSet]
  refine measureReal_mono ?_
  intro x hx
  change Peak (walk x) N (a+k) at hx
  change Peak (walk (fun i => x (g i))) n k
  refine ⟨hk, ?_, ?_⟩
  · intro j hj
    rw [walk' x j (by omega), walk' x k hk]
    exact sub_lt_sub_right (hx.2.1 _ (by omega)) _
  · intro j hj
    rw [walk' x j hj, walk' x k hk]
    exact sub_le_sub (hx.2.2 _ (by omega)) le_rfl

lemma gain_le_success {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) (hε' : ε ≤ 1)
    {k : ℕ} (hk : k ≤ n) : gain ε d ≤ success n d k := by
  by_contra! h
  obtain ⟨m, hm⟩ := exists_nat_gt (((n:ℝ)*(1-gain ε d)) / (gain ε d-success n d k))
  replace hm := (div_lt_iff₀ (sub_pos.mpr h)).mp hm
  have hb := success_sum hd hε hε' (n+m)
  have count : n+m+1 = k+m+(n+1-k) := by omega
  rw [count, Finset.sum_range_add, Finset.sum_range_add] at hb
  have one i : success (n+m) d i ≤ 1 := measureReal_le_one
  have core a (ha : a ∈ Finset.range m) : success (n+m) d (k+a) ≤ success n d k := by
    rw [add_comm k]
    apply success_sublist hk
    rw [Finset.mem_range] at ha
    omega
  replace hb := hb.trans (add_le_add
    (add_le_add (Finset.sum_le_sum fun i _ => one i) (Finset.sum_le_sum core))
    (Finset.sum_le_sum fun _ _ => one _))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_sub (show k ≤ n+1 by omega), Nat.cast_add, Nat.cast_one] at hb
  linarith

lemma success_mono {k : ℕ} (hk : k ≤ n) (d : ℝ)
    (b : Fin n → ℝ) (hb : ∀ i, if i.val < k then d ≤ b i else b i ≤ -d) :
    success n d k ≤ (Measure.pi fun i => gaussianReal (b i) 1).real
      {x | Peak (walk x) n k} := by
  let s : Fin n → ℝ := fun i => b i - drift n d k i
  have hstep i : walk s i ≤ walk s k := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h := hb j
    dsimp [s,drift]
    split_ifs at * <;> linarith
  have meas : MeasurableSet {x : Fin n → ℝ | Peak (walk x) n k} := measurable_walk peak_meas
  rw [← (pi_gaussian_shift (drift n d k) b).measureReal_preimage meas.nullMeasurableSet]
  refine measureReal_mono ?_
  intro x hx
  change Peak (walk x) n k at hx
  change Peak (walk (x+s)) n k
  have add i : walk (x+s) i = walk x i + walk s i := by
    simp [walk, ← Finset.sum_add_distrib, ite_add_ite]
  exact ⟨hk,
    fun i hi => by rw [add, add]; exact add_lt_add_of_lt_of_le (hx.2.1 i hi) (hstep i),
    fun i hi => by rw [add, add]; exact add_le_add (hx.2.2 i hi) (hstep i)⟩

/-- For sufficiently small `d > 0`, this lower bound holds uniformly
in the string length, peak index, and any sequence of signed drifts at
least `d` in magnitude (pointing the correct way). -/
theorem success_small {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 < d → d ≤ δ →
      ∀ n k : ℕ, k ≤ n → ∀ b : Fin n → ℝ,
      (∀ i, if i.val < k then d ≤ b i else b i ≤ -d) →
      (1-ε)*2*d^2 ≤
        (Measure.pi fun i => gaussianReal (b i) 1).real {x | Peak (walk x) n k} := by
  let C := (ε/2)⁻¹*8*(8*(thirdMoment 0+1))
  have hm : 0 ≤ thirdMoment 0 := integral_nonneg (fun _ => by positivity)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨min 1 (ε/C), by positivity, fun d hd hd' n k hk b hb => ?_⟩
  refine le_trans ?_ ((gain_le_success hd (half_pos hε) (by linarith) hk).trans
    (success_mono hk d b hb))
  have h₁ := third_bound (d := d) (by rw [abs_of_pos hd]; exact le_of_le_min_left hd')
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (ε/2)⁻¹*(2*d)^3 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left
    ((le_div_iff₀ hc).mp (le_of_le_min_right hd')) (sq_nonneg d)
  unfold C at h₃
  unfold gain
  linarith

end OAI.NumberTheory.Langlands.LatticeModifications.MaxLike
