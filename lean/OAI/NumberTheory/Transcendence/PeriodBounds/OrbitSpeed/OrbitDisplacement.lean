module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.Speed
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Lipschitz
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Complex
public import OAI.NumberTheory.Transcendence.Shared.Matrix.Exp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Orbit displacement calculus

* Bounds at 1 convert to sharp Lipschitz bounds, and are also
  equivalent to bounds along all exponentials.
* Displacement per unit time, along one-parameter groups.
* Its upper bounds add under summing generators (`OrbitDisplacementBound.add`),
  by Lie product formula and continuity, not requiring
  a Lipschitz orbit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

open Filter SurfaceMetric NormedSpace
open scoped Topology Matrix.Norms.Frobenius ENNReal

section Algebra
variable {V : Type*} [NormedRing V] [NormedAlgebra ℝ V] [CompleteSpace V]

-- As in Exponential.Flow.Chart (there for real matrices)
lemma local_log : ∃ f : V → V,
    HasStrictFDerivAt f (ContinuousLinearMap.id ℝ V) 1 ∧ f 1 = 0 ∧
      ∀ᶠ x in 𝓝 1, exp (f x) = x := by
  have h : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V) 0 :=
    hasStrictFDerivAt_exp_zero
  rw [← exp_zero (𝔸 := V)]
  exact ⟨_, h.to_localInverse, h.eventually_left_inverse.self_of_nhds, h.eventually_right_inverse⟩

lemma lie_product {c : ℝ → V} {a} (hc : HasDerivAt c a 0) (h0 : c 0 = 1) :
    Tendsto (fun n : ℕ => c (n : ℝ)⁻¹ ^ n) atTop (𝓝 (exp a)) := by
  obtain ⟨f, d, e, eq⟩ := local_log (V := V)
  have r : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] 0) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).mono_right
      (nhdsWithin_mono _ (fun _ h => ne_of_gt h))
  rw [← h0] at d e eq
  have diff : HasDerivAt (f ∘ c) a 0 := d.hasFDerivAt.comp_hasDerivAt _ hc
  let := NormedAlgebra.restrictScalars ℚ ℝ V
  apply ((exp_continuous.tendsto a).comp (diff.tendsto_slope.comp r)).congr'
  filter_upwards [(hc.continuousAt.continuousWithinAt.tendsto.comp r).eventually eq]
    with n hn
  simp only [Function.comp_apply] at hn ⊢
  simp only [slope_def_module, sub_zero, inv_inv, Function.comp_apply, e,
    Nat.cast_smul_eq_nsmul, exp_nsmul, hn]

end Algebra

/-! ## Speeds along homogeneous directions -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rate (f : E → ℝ) : ℝ≥0∞ := ⨆ s, ENNReal.ofReal (f s / ‖s‖)

omit [NormedSpace ℝ E] in
lemma rate_le {f : E → ℝ} (h0 : f 0 = 0) {K} (hK : 0 ≤ K) :
    rate f ≤ ENNReal.ofReal K ↔ ∀ s, f s ≤ K * ‖s‖ := by
  simp only [rate, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hK]
  apply forall_congr'
  intro s
  obtain rfl | hs := eq_or_ne s 0
  · simp [h0, hK]
  · exact div_le_iff₀ (norm_pos_iff.mpr hs)

-- Floor subdivision as in the orbit-energy limit argument for iterated periods,
-- here without a finite bound (cf also Bleach.Pace).
lemma rate_limit {f : E → ℝ} (hf : Continuous f) (h0 : f 0 = 0)
    (radial : ∀ s t, ‖s‖ = ‖t‖ → f s = f t)
    (step : ∀ s t, f (s+t) ≤ f s + f t) :
    Tendsto (fun s => ENNReal.ofReal (f s / ‖s‖)) (𝓝[≠] 0) (𝓝 (rate f)) := by
  refine tendsto_order.2 ⟨fun b hb => ?_, fun _ h => .of_forall fun s =>
    (le_iSup _ s).trans_lt h⟩
  obtain ⟨t, ht⟩ := lt_iSup_iff.mp hb
  have pos : 0 < ‖t‖ := norm_pos_iff.mpr (by rintro rfl; simp at ht)
  let n (s : E) := ⌊‖t‖ * ‖s‖⁻¹⌋₊
  have lim : Tendsto (fun s => n s * ‖s‖) (𝓝[≠] 0) (𝓝 ‖t‖) := by
    simpa [Function.comp_def,n] using (tendsto_nat_floor_mul_div_atTop pos.le).comp
      (tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)
  let v s := (n s * ‖s‖ / ‖t‖) • t
  have e s : ‖v s‖ = n s * ‖s‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ pos.ne']
  have vl : Tendsto v (𝓝[≠] 0) (𝓝 t) := by
    simpa [pos.ne'] using (lim.div_const ‖t‖).smul_const t
  have lt := (ENNReal.tendsto_ofReal (((hf.tendsto t).comp vl).div lim pos.ne')).eventually
    (lt_mem_nhds ht)
  filter_upwards [lim.eventually (lt_mem_nhds pos), lt]
    with s hs (lt : b < ENNReal.ofReal (f (v s) / _))
  have bnd (m : ℕ) : f (m • s) ≤ m * f s := by
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
      exact (step ..).trans (by gcongr)
  rw [radial _ (n s • s) (by
    rw [e, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast])] at lt
  exact lt.trans_le (ENNReal.ofReal_le_ofReal
    ((div_le_div_of_nonneg_right (bnd _) hs.le).trans_eq
      (mul_div_mul_left _ _ (left_ne_zero_of_mul hs.ne'))))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma vet {g : Matrix ι ι ℂ} : IsUnit g ↔ g.det ≠ 0 :=
  (Matrix.isUnit_iff_isUnit_det g).trans isUnit_iff_ne_zero

lemma vet_exp (a : Matrix ι ι ℂ) : (exp a).det ≠ 0 :=
  vet.mp (isUnit_exp _)

lemma vet_thick {g : Matrix ι ι ℂ} (hg : g.det ≠ 0) :
    ∀ᶠ w in 𝓝 g, w.det ≠ 0 := continuous_id.matrix_det.continuousAt.eventually_ne hg

lemma vet_one : (1 : Matrix ι ι ℂ).det ≠ 0 := by simp

variable [Digit] {A : Arena} {t : Therm}

def sway (x : ComplexState A t ι) (g : Matrix ι ι ℂ) : ℝ := dist (x.wire g) x

def OrbitDisplacementBound (x : ComplexState A t ι) (a : Matrix ι ι ℂ) (C : ℝ) : Prop :=
  ∀ s : ℝ, sway x (exp (s • a)) ≤ |s| * C

variable {x : ComplexState A t ι} {a b g h : Matrix ι ι ℂ} {B C : ℝ}

lemma OrbitDisplacementBound.mono (h : OrbitDisplacementBound x a B) (le : B ≤ C) : OrbitDisplacementBound x a C :=
  fun s => (h s).trans (by gcongr)

lemma OrbitDisplacementBound.smul (h : OrbitDisplacementBound x a B) (s : ℝ) : OrbitDisplacementBound x (s • a) (|s| * B) :=
  fun r => by rw [smul_smul, ← mul_assoc, ← abs_mul]; exact h _

variable [A.FlagInterpolation] [A.Fold] [StateSpace.WireLaw]

lemma sway_one (x : ComplexState A t ι) : sway x 1 = 0 := by simp [sway, StateSpace.wire_one]

lemma sway_mul (hg : g.det ≠ 0) (hh : h.det ≠ 0) :
    sway x (g * h) ≤ sway x g + sway x h := by
  unfold sway
  rw [StateSpace.wire_mul hg hh, add_comm]
  refine (dist_triangle _ (x.wire g) _).trans ?_
  rw [(StateSpace.isometry_wire hg).dist_eq]

lemma sway_relative (hg : g.det ≠ 0) (hm : (g⁻¹ * h).det ≠ 0) :
    sway x (g⁻¹ * h) = dist (x.wire g) (x.wire h) := by
  rw [sway, ← (StateSpace.isometry_wire hg).dist_eq, ← StateSpace.wire_mul hg hm, ← mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg), one_mul, dist_comm]

lemma sway_cont (hg : g.det ≠ 0) : ContinuousAt (sway x) g :=
  ((StateSpace.continuousAt_wire (g,x) hg).comp (f := fun g => (g,x))
    (continuousAt_id.prodMk_nhds continuousAt_const)).dist continuousAt_const

lemma OrbitDisplacementBound.zero : OrbitDisplacementBound x 0 0 := by simp [OrbitDisplacementBound, sway_one]

lemma sway_pow (hg : g.det ≠ 0) (n : ℕ) :
    sway x (g ^ n) ≤ n * sway x g := by
  induction n with
  | zero => simp [sway_one]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (sway_mul (vet.mp ((vet.mpr hg).pow n)) hg).trans (by gcongr)

lemma thrust_of_path {c : ℝ → Matrix ι ι ℂ}
    (d : HasDerivAt c a 0) (z : c 0 = 1)
    (bound : ∀ᶠ t in 𝓝 0, sway x (c t) ≤ |t| * C) :
    OrbitDisplacementBound x a C := by
  intro s
  have d' : HasDerivAt (fun t => c (s * t)) (s • a) 0 := by
    simpa using! (show HasDerivAt c a (s * 0) by simpa).scomp 0
      ((hasDerivAt_id' _).const_mul s)
  have good := d.continuousAt.eventually (vet_thick (by rw [z]; exact vet_one))
  have lim : Tendsto (fun n : ℕ => s * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s
  apply le_of_tendsto (((sway_cont (vet_exp (s • a))).tendsto).comp
    (lie_product d' (by simpa)))
  filter_upwards [lim.eventually (good.and bound), eventually_gt_atTop 0]
    with n ⟨g,h⟩ hn
  refine (sway_pow g n).trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans ?_)
  rw [abs_mul, abs_inv, Nat.abs_cast, ← mul_assoc, mul_left_comm]
  rw [mul_inv_cancel₀ (by positivity), mul_one]

lemma OrbitDisplacementBound.add (ha : OrbitDisplacementBound x a B) (hb : OrbitDisplacementBound x b C) : OrbitDisplacementBound x (a+b) (B+C) := by
  apply thrust_of_path (c := fun t => exp (t • a) * exp (t • b)) _ (by simp)
  · exact .of_forall fun t => (sway_mul (vet_exp _) (vet_exp _)).trans
      ((add_le_add (ha t) (hb t)).trans_eq (mul_add ..).symm)
  · simpa using! (MExp.deriv_zero ℝ a).mul (MExp.deriv_zero ℝ b)

lemma OrbitDisplacementBound.sum {κ : Type*} (s : Finset κ) (a : κ → Matrix ι ι ℂ) (c : κ → ℝ)
    (h : ∀ i ∈ s, OrbitDisplacementBound x (a i) (c i)) :
    OrbitDisplacementBound x (∑ i ∈ s, a i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using OrbitDisplacementBound.zero (x := x)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

omit [A.FlagInterpolation] [A.Fold] [StateSpace.WireLaw] in
lemma OrbitBound_mono (hx : OrbitBound x B) (le : B ≤ C) : OrbitBound x C :=
  ⟨hx.1.trans le, fun ε hε =>
    (hx.2 ε hε).mono fun _ h => h.trans (by gcongr)⟩

lemma orbit_iff :
    OrbitBound x B ↔ 0 ≤ B ∧ ∀ a, OrbitDisplacementBound x a (B * ‖a‖) := by
  constructor
  · intro hx
    refine ⟨hx.1, fun a s => ?_⟩
    have lim : Tendsto (fun ε => |s| * ((B + ε) * ‖a‖)) (𝓝[>] 0) (𝓝 (|s| * (B * ‖a‖))) := by
      simpa using (((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        (tendsto_id (α := ℝ) (x := 𝓝 0))).const_add B).mul_const ‖a‖).const_mul |s|
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have d : HasDerivAt (fun t : ℝ => 1 + t • a) a 0 := by
      simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add 1
    refine thrust_of_path d (by simp) ?_ s
    have lim := d.continuousAt.tendsto
    simp only [zero_smul, add_zero] at lim
    filter_upwards [lim.eventually (hx.2 ε hε)] with t ht
    exact ht.trans (by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_left_comm])
  · rintro ⟨pos,h⟩
    obtain ⟨f, d, e, eq⟩ := local_log (V := Matrix ι ι ℂ)
    refine ⟨pos, ?_⟩
    have p : Tilt (𝓝 1) (sway x) (fun g => ‖f g‖) B := by
      apply Tilt.of_le _ (fun _ => norm_nonneg _)
      filter_upwards [eq] with g hg
      have hz := h (f g) 1
      have hg : exp (f g) = g := hg
      rw [one_smul, hg, abs_one, one_mul] at hz
      exact hz
    have tf : Tilt (𝓝 1) (fun g => ‖f g‖) (fun g => ‖g - 1‖) 1 := by
      intro c hc
      filter_upwards [d.hasFDerivAt.isLittleO.bound (sub_pos.mpr hc)] with g hg
      simp only [e, sub_zero, ContinuousLinearMap.id_apply, sub_mul, one_mul] at hg
      exact (norm_sub_norm_le _ _).trans hg |> (sub_le_sub_iff_right _).mp
    intro ε hε
    exact p.trans tf pos (B + ε) (by simpa)

omit [A.FlagInterpolation] [A.Fold] [StateSpace.WireLaw] in
lemma orbit_tilt (hx : OrbitBound x B) :
    Tilt (𝓝 1) (sway x) (fun g => ‖g - 1‖) B := by
  intro c hc
  simpa using! hx.2 (c - B) (sub_pos.mpr hc)

omit [Digit] [A.FlagInterpolation] [A.Fold] [StateSpace.WireLaw] in
lemma vet_small (h : dist g 1 < 1) : g.det ≠ 0 :=
  vet.mp (Classical.byContradiction fun hn => nonunits.subset_compl_ball hn h)

omit [Digit] [A.FlagInterpolation] [A.Fold] [StateSpace.WireLaw] in
lemma relative_bound {r : ℝ} (hr : r < 1) (hg : dist g 1 ≤ r) :
    ‖g⁻¹ * h - 1‖ ≤ (1 - r)⁻¹ * dist g h := by
  let v := g⁻¹ * h - 1
  have e : v = (h - g) + (1 - g) * v := by
    rw [sub_mul, one_mul]
    have : g * v = h - g := by
      unfold v
      rw [mul_sub, ← mul_assoc,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (vet_small (hg.trans_lt hr))),
        one_mul, mul_one]
    rw [this]
    abel
  rw [le_inv_mul_iff₀ (sub_pos.mpr hr), sub_mul, one_mul, sub_le_iff_le_add,
    dist_comm, dist_eq_norm]
  refine (congrArg norm e).trans_le ((norm_add_le ..).trans (by
    gcongr
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right
      (by simpa [← dist_eq_norm, dist_comm]) (norm_nonneg _))))

lemma orbit_near (hx : OrbitBound x B)
    {r : ℝ} (hr : r < 1) (hg : dist g 1 ≤ r) (hh : dist h 1 ≤ r) :
    dist (x.wire g) (x.wire h) ≤ B * (1 - r)⁻¹ * dist g h := by
  apply dist_le_of_pointed (convex_closedBall 1 r) _ hg hh
  intro p hp
  change dist p 1 ≤ r at hp
  have up := vet_small (hp.trans_lt hr)
  have tp : Tendsto (p⁻¹ * ·) (𝓝 p) (𝓝 1) :=
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr up)) ▸ tendsto_const_nhds.mul tendsto_id
  have le : Tilt (𝓝 p) (fun q => dist (x.wire p) (x.wire q)) (fun q => ‖p⁻¹ * q - 1‖) B :=
    ((orbit_tilt hx).comp tp).congr
      ((tp.eventually (vet_thick vet_one)).mono fun _ e => sway_relative up e) .rfl
  exact le.trans (Tilt.of_le (.of_forall fun _ => relative_bound hr hp)
    (fun _ => dist_nonneg)) hx.1

lemma orbit_direct (hx : OrbitBound x B) (hg : g.det ≠ 0)
    (hh : ‖g⁻¹ * h - 1‖ ≤ 1/2) :
    dist (x.wire g) (x.wire h) ≤ 2 * B * ‖g⁻¹ * h - 1‖ := by
  rw [← dist_eq_norm] at hh ⊢
  rw [← sway_relative hg (vet_small (hh.trans_lt (by norm_num))), mul_comm 2]
  convert orbit_near hx (by norm_num) hh (show dist 1 1 ≤ _ by simp)
  · rw [StateSpace.wire_one, sway]
  · norm_num

lemma orbit_pitch (hx : OrbitBound x B) : Pitch (fun g => x.wire g) 1 B := by
  intro c hc
  have lim : Tendsto (fun r : ℝ => B * (1 - r)⁻¹) (𝓝[>] 0) (𝓝 B) := by
    have t : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((t.const_sub 1).inv₀ (by norm_num)).const_mul B
  obtain ⟨r, pos, lt, le⟩ := ((eventually_mem_nhdsWithin).and
    (((eventually_lt_nhds (show (0:ℝ)<1 by simp)).filter_mono nhdsWithin_le_nhds).and
    (lim.eventually (gt_mem_nhds hc)))).exists
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (Metric.closedBall_mem_nhds 1 pos) (Metric.closedBall_mem_nhds 1 pos)]
    with p hp
  exact (orbit_near hx lt hp.1 hp.2).trans
    (mul_le_mul_of_nonneg_right le.le dist_nonneg)

lemma pitch_relative {E : Type*} [PseudoMetricSpace E] {e : E} {c : E → Matrix ι ι ℂ}
    (hx : OrbitBound x B) (hc : (c e).det ≠ 0) (h : Pitch (fun z => (c e)⁻¹ * c z) e C) :
    Pitch (fun z => x.wire (c z)) e (B * C) := by
  let f z := (c e)⁻¹ * c z
  change Pitch f e C at h
  have fe : f e = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hc)
  have o : Pitch (fun g => x.wire g) (f e) B := by rw [fe]; exact orbit_pitch hx
  refine (o.chain h hx.1).congr ?_ .rfl
  have lim := h.continuousAt.tendsto
  rw [fe] at lim
  rw [nhds_prod_eq]
  have shift : ∀ᶠ z in 𝓝 e, (x.wire (f z)).wire (c e) = x.wire (c z) := by
    filter_upwards [lim.eventually (vet_thick vet_one)] with z hz
    rw [← StateSpace.wire_mul hc hz]
    unfold f
    rw [← mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hc), one_mul]
  filter_upwards [tendsto_fst.eventually shift, tendsto_snd.eventually shift] with p ha hb
  rw [Function.comp_apply, Function.comp_apply, ← (StateSpace.isometry_wire hc).dist_eq, ha, hb]

lemma orbit_local : OrbitLip x ↔
    LocallyLipschitzOn {g : Matrix ι ι ℂ | g.det ≠ 0} (fun g => x.wire g) := by
  constructor
  · rintro ⟨B, hx⟩ g hg
    have h : Pitch (g⁻¹ * ·) g ‖g⁻¹‖ :=
      Tilt.of_le (.of_forall fun p => by rw [dist_eq_norm, ← mul_sub, dist_eq_norm]; exact norm_mul_le ..)
        (fun _ => dist_nonneg)
    obtain ⟨K, s, hs, hl⟩ := (pitch_relative (c := id) hx hg h).exists_lip
    exact ⟨K, s, mem_nhdsWithin_of_mem_nhds hs, hl⟩
  · intro hl
    obtain ⟨K, s, hs, h⟩ := hl (x := 1) vet_one
    have hs : s ∈ 𝓝 1 := (nhdsWithin_eq_nhds.mpr (vet_thick vet_one)).ge hs
    refine ⟨K, K.coe_nonneg, fun ε hε => ?_⟩
    filter_upwards [hs] with g hg
    have := h.dist_le_mul _ hg _ (mem_of_mem_nhds hs)
    rw [StateSpace.wire_one, dist_eq_norm] at this
    exact this.trans (by gcongr; linarith)

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
