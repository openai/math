module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.DiskExcursions

/-!
# Plane charts and outer truncations

Sup-norm pair coordinates, bounded chart changes on compacta.
Perforation geometry and parallelogram truncations avoiding all holes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open Set Metric Filter
open scoped UpperHalfPlane Topology

lemma inc_add (m n : Plane ℤ) : inc (m+n) = inc m + inc n := by
  ext; simp [inc]

lemma inc_sub (m n : Plane ℤ) : inc (m-n) = inc m - inc n := by
  ext; simp [inc]

lemma inc_zero : inc 0 = 0 := by ext; simp [inc]

lemma inc_isometry : Isometry inc :=
  Isometry.piMap (fun _ : Bool => ((↑) : ℤ → ℝ)) (fun _ => Real.isometry_intCast)

lemma inc_norm (v : Plane ℤ) : ‖inc v‖ = ‖v‖ := by
  simpa [inc_zero] using inc_isometry.dist_eq v 0

def readZ (τ : ℍ) (z : ℂ) (i : Bool) : ℝ :=
  if i then z.im / τ.im else z.re - τ.re * (z.im / τ.im)

def basis (τ : ℍ) : Basis where
  toFun := Z τ
  invFun := readZ τ
  left_inv v := by
    ext i
    cases i <;> simp [Z, readZ, τ.im_ne_zero]
  right_inv z := by
    apply Complex.ext <;> simp [Z, readZ, mul_div_cancel₀ _ τ.im_ne_zero]
  map_add' := by intros; simp [Z]; ring
  map_smul' := by intros; simp [Z, Complex.real_smul]; ring
  continuous_toFun := by unfold Z; fun_prop
  continuous_invFun := continuous_pi fun i => by cases i <;> simp [readZ] <;> fun_prop

lemma Z_add (τ : ℍ) (u v : Plane ℝ) : Z τ (u+v) = Z τ u + Z τ v := map_add (basis τ) _ _
lemma Z_sub (τ : ℍ) (u v : Plane ℝ) : Z τ (u-v) = Z τ u - Z τ v := map_sub (basis τ) _ _
lemma Z_zero (τ : ℍ) : Z τ 0 = 0 := map_zero (basis τ)

lemma basis_cont : Continuous (fun τ => (basis τ).toContinuousLinearMap) := by
  refine continuous_clm_apply.mpr fun v => ?_
  change Continuous (fun τ => Z τ v)
  unfold Z
  fun_prop

lemma basis_symm_cont : Continuous (fun τ => (basis τ).symm.toContinuousLinearMap) := by
  refine continuous_clm_apply.mpr fun z => continuous_pi fun i => ?_
  change Continuous (fun τ => readZ τ z i)
  cases i <;> simp [readZ] <;> fun_prop (disch := exact UpperHalfPlane.im_ne_zero)

lemma basis_bound {K} (hK : IsCompact K) :
    ∃ B, 1 ≤ B ∧ ∀ τ ∈ K,
      ‖(basis τ).toContinuousLinearMap‖ ≤ B ∧
      ‖(basis τ).symm.toContinuousLinearMap‖ ≤ B := by
  obtain ⟨b, h⟩ := (hK.image (basis_cont.norm.max basis_symm_cont.norm)).bddAbove
  exact ⟨_, le_max_left 1 b, fun _ hτ =>
    max_le_iff.mp ((h (mem_image_of_mem _ hτ)).trans (le_max_right ..))⟩

lemma basis_I : ‖(basis UpperHalfPlane.I).symm.toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  change ‖readZ UpperHalfPlane.I z i‖ ≤ ‖z‖
  cases i <;> simp [readZ, Complex.abs_im_le_norm, Complex.abs_re_le_norm]

/-! ## Perforation -/

variable {Ω : Set ℂ} {r : ℝ}

lemma convBay (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : Convex ℝ Ω) : ExteriorBallDomain Ω := by
  refine ⟨ho, hb, fun z hz => ?_⟩
  have no : z ∉ Ω := by rw [← ho.interior_eq]; exact hz.2
  obtain ⟨f, sep⟩ := geometric_hahn_banach_open_point hc ho no
  obtain ⟨v, hv, max⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn
    ⟨_, mem_closedBall_self zero_le_one⟩ f.continuous.continuousOn
  have dis (x) (hx : x ∈ Ω) : 1 < dist (z+v) x := by
    by_contra! d
    rw [dist_eq_norm, ← mem_closedBall_zero_iff] at d
    have h : f (z+v-x) ≤ f v := max d
    rw [map_sub, map_add] at h
    linarith only [h, sep x hx]
  refine ⟨z+v, ?_, disjoint_left.mpr fun x dx hx => ?_⟩
  · obtain ⟨x, hx, src⟩ := Metric.mem_closure_iff.mp hz.1 1 zero_lt_one
    exact fun e => (dis x hx).asymm (e ▸ src)
  · refine not_lt_of_ge (dis x hx).le ?_
    rw [dist_comm]
    exact lt_of_lt_of_le (mem_ball.mp dx) (by simpa using hv)

/-- Domain with closed disks about a closed set of centers removed. -/
def holes (Ω P : Set ℂ) (r : ℝ) : Set ℂ :=
  {z ∈ Ω | ∀ p ∈ P, r < dist z p}

lemma perforate_eq (Ω : Set ℂ) (p) (r) :
    perforate Ω p r = holes Ω (range p) r := by simp [perforate, holes]

variable {P : Set ℂ}

lemma holes_open (ho : IsOpen Ω) (hp : IsClosed P) : IsOpen (holes Ω P r) := by
  rcases P.eq_empty_or_nonempty with e | ne
  · simpa [holes, e] using ho
  have e : holes Ω P r = Ω ∩ {z | r < infDist z P} := by
    ext z; simp only [holes, mem_ofPred, mem_inter_iff, and_congr_right_iff]
    obtain ⟨p, pp, d⟩ := hp.exists_infDist_eq_dist ne z
    exact fun _ => ⟨fun h => d.symm ▸ h p pp, fun h _ pq =>
      h.trans_le (infDist_le_dist_of_mem pq)⟩
  rw [e]
  exact ho.inter (isOpen_lt continuous_const (continuous_infDist_pt _))

lemma holes_gap {z p} (hz : z ∈ closure (holes Ω P r)) (pp : p ∈ P) :
    r ≤ dist z p :=
  (isClosed_le continuous_const (continuous_id.dist continuous_const)).closure_subset
    (by exact closure_mono (show holes Ω P r ⊆ {z | r ≤ dist z p}
      from fun _ hx => (hx.2 p pp).le) hz)

lemma holes_sub : holes Ω P r ⊆ Ω := fun _ hx => hx.1

lemma holes_front (ho : IsOpen Ω) (hp : IsClosed P)
    {z} (hz : z ∈ frontier (holes Ω P r)) :
    z ∈ frontier Ω ∨ ∃ p ∈ P, dist z p = r := by
  by_cases m : z ∈ Ω
  · right
    by_contra! no
    exact hz.2 ((holes_open ho hp).interior_eq.symm ▸
      (show z ∈ holes Ω P r from ⟨m, fun p pp =>
        (holes_gap hz.1 pp).lt_of_ne (no p pp).symm⟩))
  · exact .inl ⟨closure_mono holes_sub hz.1, fun hi => m (interior_subset hi)⟩

lemma holes_bay (h : ExteriorBallDomain Ω) (hp : IsClosed P) (hr : 0 < r) : ExteriorBallDomain (holes Ω P r) := by
  refine ⟨holes_open h.isOpen hp, h.bounded.subset holes_sub, fun z hz => ?_⟩
  rcases holes_front h.isOpen hp hz with m | ⟨p, pp, e⟩
  · obtain ⟨a, n, d⟩ := h.tangent z m
    exact ⟨a, n, d.mono_right holes_sub⟩
  · exact ⟨p, dist_pos.mp (e.trans_gt hr), disjoint_left.mpr
      fun w d m => (m.2 p pp).asymm ((mem_ball.mp d).trans_eq e)⟩

lemma closed_grid (L : Basis) (u : ℂ) :
    Topology.IsClosedEmbedding (fun n => u + L (inc n)) :=
  (Homeomorph.addLeft u).isClosedEmbedding.comp
    (L.toHomeomorph.isClosedEmbedding.comp inc_isometry.isClosedEmbedding)

/-! ## Outer truncation -/

lemma cube_parallel (L : Basis) (v : Plane ℝ) (m : ℕ) :
    Parallel L (L '' ball v (m+1/2)) := by
  refine ⟨(fun i => v i - (m+1/2)), 2*m+1, ?_⟩
  congr 1
  ext x
  rw [mem_ball, dist_eq_norm, pi_norm_lt_iff (by positivity), mem_ofPred]
  refine forall_congr' fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt, mem_Ioo]
  push_cast
  constructor <;> intro h <;> constructor <;> linarith

lemma half_gap (m : ℕ) (v : Plane ℝ) (hv : ‖v‖ = m+1/2) (n : Plane ℤ) :
    1/2 ≤ ‖v - inc n‖ := by
  by_contra! low
  have lt : ‖inc n‖ < m+1 := by
    rw [norm_sub_rev] at low
    linarith only [hv, low, norm_sub_norm_le (inc n) v]
  have small : ‖inc n‖ ≤ m := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have h := (pi_norm_lt_iff (by positivity)).mp lt i
    simp only [inc, Real.norm_eq_abs] at h ⊢
    norm_cast at h ⊢
    omega
  linarith only [hv, low, small, norm_sub_norm_le v (inc n)]

lemma truncate (L : Basis) (hr : ‖L.symm.toContinuousLinearMap‖ * r < 1/2)
    (R : ℝ) (u : ℂ) :
    ∃ Ω, Parallel L Ω ∧ ball 0 R ⊆ Ω ∧ IsOpen Ω ∧
      Bornology.IsBounded Ω ∧ Convex ℝ Ω ∧
      ∀ z ∈ frontier Ω, ∀ n, r < dist z (u + L (inc n)) := by
  let v := L.symm u
  obtain ⟨a, sub⟩ := (L.symm.lipschitzWith.isBounded_image
    (show Bornology.IsBounded (ball 0 R) from isBounded_ball)).subset_ball v
  obtain ⟨m, ma⟩ := exists_nat_gt a
  refine ⟨_, cube_parallel L v m, ?_, L.isOpenMap _ isOpen_ball,
    L.lipschitzWith.isBounded_image isBounded_ball,
    (convex_ball _ _).linear_image L.toLinearMap, ?_⟩
  · exact fun x hx => ⟨_, ball_subset_ball (by linarith) (sub ⟨_, hx, rfl⟩), L.apply_symm_apply x⟩
  intro z hz n
  change z ∈ frontier (L.toHomeomorph '' _) at hz
  rw [← L.toHomeomorph.image_frontier, frontier_ball _ (by positivity)] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [mem_sphere, dist_eq_norm] at hx
  change r < dist (L x) _
  rw [dist_eq_norm]
  refine lt_of_mul_lt_mul_left ?_ (norm_nonneg L.symm.toContinuousLinearMap)
  refine lt_of_lt_of_le hr ((half_gap m _ hx n).trans ?_)
  simpa [map_sub, map_add, sub_add_eq_sub_sub, v] using
    L.symm.toContinuousLinearMap.le_opNorm (L x - (u + L (inc n)))

lemma hole_pos (C k : ℝ) : 0 < holeRadius C k := Real.exp_pos _

lemma hole_small (C B : ℝ) (hC : 0 < C) :
    ∀ᶠ k in atTop, B * holeRadius C k < 1/2 := by
  have t : Tendsto (holeRadius C) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hC))
  have lt : B*0 < 1/2 := by simp
  exact (t.const_mul B).eventually (gt_mem_nhds lt)
end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
