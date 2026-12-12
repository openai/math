module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.RelativeBlocks

/-!
# Stability at hits

Perturbing a hot block gives a frequency-zero test times a tiny
holomorphic family. Estimates uniform on compacta off half-lattice.
-/

@[expose] public section
noncomputable section

open Metric Set Real Filter
open scoped Topology Matrix Matrix.Norms.Elementwise UpperHalfPlane BigOperators

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

lemma halfGap_shift (v n) : halfGap (v + inc n) = halfGap v := by
  rw [halfGap, smul_add, show (2:ℝ) • inc n = inc (n+n) by rw [two_smul,inc_add],gap_shift]
  rfl

lemma halfGap_pos (τ v) : 0 < halfGap v ↔ Z τ v ∉ seeds τ := by
  rw [halfGap, div_pos_iff_of_pos_right zero_lt_two, gap_pos, seeds_Z]

/-- Half lattice gap is bounded below, on compacta. -/
lemma dry {B} (hB : IsCompact B) (h : ∀ β ∈ B, (2:ℝ) • β ∉ range inc) :
    ∃ x, 0 ≤ x ∧ ∀ β ∈ B, exp (-x) ≤ halfGap β := by
  have p β (m : β ∈ B) : 0 < halfGap β := half_pos (gap_pos.mpr (h β m))
  have c : Continuous halfGap := by
    unfold halfGap gap
    apply Continuous.div_const
    exact (continuous_infDist_pt (range inc)).comp
      (show Continuous fun v : Plane ℝ => (2:ℝ) • v by fun_prop)
  obtain ⟨x,u⟩ := hB.exists_bound_of_continuousOn (c.continuousOn.log fun β m => (p β m).ne')
  exact ⟨_,le_max_left 0 x,fun β m =>
    (exp_le_exp.mpr (neg_le_neg ((u β m).trans (le_max_right 0 x)))).trans
      (exp_neg_abs_log (p β m))⟩

lemma Calm.knot {τ T β x} (c : Calm τ T) (hx : 0 ≤ x) (m : exp (-x) ≤ halfGap β)
    {z n} (d : dist z (knotPoint τ β n) ≤ exp (-(T+x+1))) :
    z ∉ seeds τ ∧ strain τ z ≤ T+x+1 := by
  have := c.pos
  rw [knotPoint, add_comm, dist_comm] at d
  rw [← halfGap_shift β n] at m
  have r : exp (-(T+x)) ≤ infDist (Z τ (β + inc n)) (seeds τ) :=
    (exp_le_exp.mpr (neg_le_neg (c.strain_halfGap hx m))).trans
      (inf_strain ((halfGap_pos ..).mp ((exp_pos _).trans_le m)))
  have g : exp (-(T+x+1)) ≤ infDist z (seeds τ) := by
    rw [show -(T+x) = 1 + -(T+x+1) by ring, exp_add] at r
    have := (r.trans infDist_le_infDist_add_dist).trans (add_le_add le_rfl d)
    nlinarith [add_one_le_exp 1, exp_pos (-(T+x+1))]
  exact ⟨inf_pos.mpr ((exp_pos _).trans_le g),strain_le (by positivity) g⟩

def toast (T x : ℝ) := 2 * (9*T + log 4 + 4*x + √(Level.sea 2))

lemma Calm.toast_bill {τ T β x} (c : Calm τ T) (hx : 0 ≤ x) (m : exp (-x) ≤ halfGap β)
    (l : Level) (w : l.Half) :
    0 ≤ toast T x ∧ Bill (l.warm τ β w) ((toast T x)^2) := by
  have := c.pos
  have := log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  refine ⟨by unfold toast; positivity,Level.hot_bill (by positivity) fun p => ?_⟩
  have cp : 0 ≤ l.cold p := abs_nonneg _
  apply bill_abs
  rw [Level.old_Z,Level.block]
  split
  · exact ⟨_,receipt_unitary (one_mem _),fun i => by rw [Pi.zero_apply,abs_zero]; positivity⟩
  next hp =>
    have q := c.toChop.bound hx cp m (l.cold_le w hp)
    obtain ⟨r,R⟩ := exists_receipt q.1
    exact ⟨_,R,q.2 r R⟩

def normalizationRatio (τ : ℍ) (β : Plane ℝ) (δ : ℂ) : ℂ := thetaNormalization τ (Z τ β + δ) / thetaNormalization τ (Z τ β)

lemma cuffRatio_zero {τ β} (h : Z τ β ∉ seeds τ) : normalizationRatio τ β 0 = 1 := by
  rw [normalizationRatio,add_zero, div_self (cuff_ne h)]

lemma knot_zero (τ β) : knotPoint τ β 0 = Z τ β := by rw [knotPoint,inc_zero,zero_add]

lemma knot_delta (τ β δ) : dist (Z τ β+δ) (knotPoint τ β 0) = ‖δ‖ := by
  rw [knot_zero,dist_eq_norm,add_sub_cancel_left]

/-- Posture of an anchor for the perturbation argument. -/
structure Tie (τ : ℍ) (β : Plane ℝ) (C : ℝ) : Prop where
  three : 3 ≤ C
  tight {n z} (d : dist z (knotPoint τ β n) ≤ C⁻¹) :
    z ∉ seeds τ ∧ strain τ z ≤ C
  slack {δ} (d : ‖δ‖ ≤ C⁻¹) : ‖normalizationRatio τ β δ - 1‖ ≤ 1/2
  rel {δ} (d : ‖δ‖ ≤ C⁻¹) (l : Level) (w : l.Half) (p) : ‖l.relative τ β w p δ‖ ≤ C/2
  warm (l : Level) (w : l.Half) : Bill (l.warm τ β w) (C^2)

lemma cuff_cont {X : Type*} [TopologicalSpace X] {t : X → ℍ} {z : X → ℂ} {s : Set X}
    (ct : Continuous t) (cz : Continuous z) (m : ∀ x ∈ s, z x ∉ seeds (t x)) :
    ContinuousOn (fun x => thetaNormalization (t x) (z x)) s :=
  (cont_theta ct (continuous_const.mul cz)).continuousOn.div
    (((cont_theta ct cz).pow 4).continuousOn) (fun x hx => pow_ne_zero _ (theta_ne (m x hx)))

lemma ties (K : Set ℍ) (hK : IsCompact K)
    (B : Set (Plane ℝ)) (hB : IsCompact B) (h : ∀ β ∈ B, (2:ℝ) • β ∉ range inc) :
    ∀ᶠ C in atTop, 3 ≤ C ∧ ∀ τ ∈ K, ∀ β ∈ B, Tie τ β C := by
  obtain ⟨x,hx,g⟩ := dry hB h
  obtain ⟨T,hT,c⟩ := calm hK
  let r := exp (-(T+x+1))
  let s := (K ×ˢ B) ×ˢ closedBall (0:ℂ) r
  have hs : IsCompact s := (hK.prod hB).prod (isCompact_closedBall _ _)
  let z := fun a : (ℍ × Plane ℝ) × ℂ => Z a.1.1 a.1.2
  have cz : Continuous z := cont_Z (by fun_prop) (by fun_prop)
  have y0 : ∀ a ∈ s, z a ∉ seeds a.1.1 :=
    fun _ m => (seeds_Z ..).not.mpr (h _ m.1.2)
  have y1 : ∀ a ∈ s, z a + a.2 ∉ seeds a.1.1 :=
    fun a m => ((c _ m.1.1).knot hx (g _ m.1.2) (n := 0) (by
      dsimp [z]; rw [knot_delta]; exact mem_closedBall_zero_iff.mp m.2)).1
  obtain ⟨A,hA,f⟩ := RelativeThetaMatrix.transfer
    (hs.image (f := fun a => (a.1.1,z a,z a+a.2)) (by fun_prop)) (by
      rintro _ _ _ ⟨a,m,e⟩
      cases e
      exact ⟨y0 a m,y1 a m⟩)
  have cr : ContinuousOn (fun a => normalizationRatio a.1.1 a.1.2 a.2) s :=
    (cuff_cont (by fun_prop) (cz.add continuous_snd) y1).div
      (cuff_cont (by fun_prop) cz y0) (fun a m => cuff_ne (y0 a m))
  let := UpperHalfPlane.isEmbedding_coe.isInducing.comapPseudoMetricSpace
  obtain ⟨ε,p,u⟩ := (Metric.uniformContinuousOn_iff (s := s)).mp
    (hs.uniformContinuousOn_of_continuous cr) (1/2) (by norm_num)
  filter_upwards [eventually_ge_atTop (3:ℝ), eventually_ge_atTop (T+x+1), eventually_ge_atTop (2*A),
      eventually_ge_atTop (toast T x), eventually_ge_atTop r⁻¹, eventually_gt_atTop ε⁻¹]
    with C hC t a b k d
  refine ⟨hC, fun τ m β n => ?_⟩
  have pos : 0 < C := by positivity
  have lim : C⁻¹ ≤ r := (inv_le_comm₀ pos (exp_pos _)).mpr k
  have mem {δ} (hδ : ‖δ‖ ≤ C⁻¹) : ((τ,β),δ) ∈ s :=
    ⟨⟨m,n⟩, mem_closedBall_zero_iff.mpr (hδ.trans lim)⟩
  have mem0 := mem (δ := 0) (by rw [norm_zero]; positivity)
  refine ⟨hC,fun l => ?_,fun {δ} l => ?_,fun l M w i =>
    (f _ _ _ ⟨_,mem l,rfl⟩ M w i).trans (by linarith),fun M w => ?_⟩
  · exact ((c τ m).knot hx (g β n) (l.trans lim)).imp_right (·.trans t)
  · rw [← cuffRatio_zero (y0 _ mem0),← dist_eq_norm]
    exact (u _ (mem l) _ mem0 (by
      simpa [Prod.dist_eq,p] using l.trans_lt ((inv_lt_comm₀ pos p).mpr d))).le
  · obtain ⟨p₀, bill⟩ := (c τ m).toast_bill hx (g β n) M w
    exact bill.mono (by gcongr)

/-- Scalar test, and normalizedBlock: tiny unimodular factor. -/
def normalizationRoot (τ β δ) := normalizationRatio τ β δ ^ (2⁻¹:ℂ)

lemma bob_sq (τ β δ) : normalizationRoot τ β δ ^ 2 = normalizationRatio τ β δ :=
  Complex.cpow_ofNat_inv_pow _ 2

lemma Level.white (l : Level) (τ β w) {p} (hp : p ≠ 0) (δ) :
    normalizationRoot τ β δ ^ 2 = (l.relative τ β w p δ).det := by
  rw [bob_sq,normalizationRatio,thetaNormalization,thetaNormalization,relative,Matrix.det_mul,Matrix.det_nonsing_inv,
    old_det _ _ _ hp,old_det _ _ _ hp, Ring.inverse_eq_inv, ← div_eq_inv_mul,
    mul_div_mul_left _ _ (l.band_ne _ _ hp)]

def Level.normalizedBlock (l : Level) (τ β w p δ) :=
  (if p = 0 then 1 else normalizationRoot τ β δ)⁻¹ • l.relative τ β w p δ

namespace Tie
open Level

variable {τ : ℍ} {β : Plane ℝ} {C : ℝ} (h : Tie τ β C)
include h

lemma two : 2 ≤ C := (by norm_num : (2:ℝ) ≤ 3).trans h.three

lemma one : 1 ≤ C := one_le_two.trans h.two

lemma clean {δ} (d : δ ∈ ball (0:ℂ) C⁻¹) : Z τ β + δ ∉ seeds τ :=
  (h.tight (n := 0) (by rw [knot_delta]; exact (mem_ball_zero_iff.mp d).le)).1

lemma far : Z τ β ∉ seeds τ := by
  simpa using h.clean (mem_ball_self (by have := h.one; positivity))

lemma root : normalizationRoot τ β 0 = 1 := by rw [normalizationRoot, cuffRatio_zero h.far, Complex.one_cpow]

lemma branch : DifferentiableOn ℂ (normalizationRoot τ β) (ball 0 C⁻¹) := by
  intro δ d
  have dc : DifferentiableAt ℂ (thetaNormalization τ) (Z τ β + δ) :=
    (shell_entire τ _).div ((theta_holo τ _).pow 4)
      (pow_ne_zero _ (theta_ne (h.clean d)))
  have dr : DifferentiableAt ℂ (normalizationRatio τ β) δ :=
    (dc.comp δ (differentiableAt_id.const_add _)).div_const _
  exact (dr.cpow_const (Complex.ball_one_subset_slitPlane (by
    rw [mem_ball, dist_eq_norm]
    exact (h.slack (mem_ball_zero_iff.mp d).le).trans_lt (by norm_num)
  ))).differentiableWithinAt

lemma length {δ} (d : δ ∈ ball (0:ℂ) C⁻¹) :
    1/2 ≤ ‖normalizationRoot τ β δ‖ ∧ ‖normalizationRoot τ β δ‖ ≤ 2 := by
  have g := abs_le.mp ((abs_norm_sub_norm_le ..).trans (h.slack (mem_ball_zero_iff.mp d).le))
  rw [← bob_sq, norm_pow, norm_one] at g
  constructor <;> nlinarith [norm_nonneg (normalizationRoot τ β δ)]

lemma nz {δ} (d : δ ∈ ball (0:ℂ) C⁻¹) : normalizationRoot τ β δ ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le (h.length d).1)

variable {l : Level} (w : l.Half)

lemma base_det (p) : IsUnit (l.old τ w p (Z τ β)).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (l.old_unit _ _ _ h.far)

lemma unroll (p) (δ) (d : δ ∈ ball (0:ℂ) C⁻¹) :
    l.relative τ β w p δ = (if p = 0 then 1 else normalizationRoot τ β δ) • l.normalizedBlock τ β w p δ := by
  rw [normalizedBlock,smul_inv_smul₀]
  split
  · exact one_ne_zero
  exact h.nz d

lemma zero (p) : l.normalizedBlock τ β w p 0 = 1 := by
  rw [normalizedBlock,h.root,ite_self,inv_one,one_smul,relative, add_zero,
    Matrix.nonsing_inv_mul _ (h.base_det w p)]

lemma tiny_holo (p) : DifferentiableOn ℂ (l.normalizedBlock τ β w p) (ball 0 C⁻¹) := by
  have r : DifferentiableOn ℂ (l.relative τ β w p) (ball 0 C⁻¹) := by
    intro δ d
    have a := (l.old_holo _ w p (theta_ne (h.clean d))).comp δ
      (differentiableAt_id.const_add (Z τ β))
    exact (OAI.Analysis.DifferentiableAt.matrix_mul (differentiableAt_const _) a).differentiableWithinAt
  unfold normalizedBlock
  split
  · simpa
  exact (h.branch.inv (fun _ d => h.nz d)).smul r

lemma tiny_det (p) (δ) (d : δ ∈ ball (0:ℂ) C⁻¹) : (l.normalizedBlock τ β w p δ).det = 1 := by
  rw [normalizedBlock,Matrix.det_smul,Fintype.card_bool]
  split
  next e => simp [e,relative,old_zero]
  next hp => rw [← white _ _ _ _ hp, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (h.nz d))]

lemma tiny_bound (p) (δ) (d : δ ∈ ball (0:ℂ) C⁻¹) (i j) : ‖l.normalizedBlock τ β w p δ i j‖ ≤ C := by
  refine (Matrix.norm_entry_le_entrywise_sup_norm _).trans ?_
  rw [normalizedBlock,norm_smul,norm_inv]
  refine (mul_le_mul (b := 2) ?_ (h.rel (mem_ball_zero_iff.mp d).le l w p)
    (norm_nonneg _) (by norm_num)).trans (by linarith)
  split
  · norm_num
  · simpa using inv_anti₀ (by norm_num) (h.length d).1

lemma hit_test (δ : l.F → ℂ) (d : ∀ f, δ f ∈ ball 0 C⁻¹) {k} (hk : 1 ≤ k) :
    l.Test (fun f _ => normalizationRoot τ β (δ f)) k C := by
  refine ⟨fun f _ => h.nz (d f),fun _ => Finset.expect_le Finset.univ_nonempty fun f _ => ?_,
    test_unit (fun f _ => h.nz (d f))⟩
  refine sq_le_sq' ?_ ?_
  · have := log_le_log (by norm_num) (h.length (d f)).1
    rw [one_div,log_inv] at this
    nlinarith [log_le_sub_one_of_pos zero_lt_two,h.two]
  · have := log_le_log (norm_pos_iff.mpr (h.nz (d f))) (h.length (d f)).2
    nlinarith [log_le_sub_one_of_pos zero_lt_two,h.two]

lemma hit_eq (n) (ζ δ : l.F → ℂ) (e : ∀ f, ζ f = knotPoint τ β (n f) + δ f) (d : ∀ f, δ f ∈ ball 0 C⁻¹) :
    l.basket (l.old τ w) ζ =
      l.slide n * (fun _ => l.warm τ β w) *
        l.test (fun f _ => normalizationRoot τ β (δ f)) *
        (fun f => ctrl (fun p => l.normalizedBlock τ β w p (δ f))) := by
  funext f
  rw [basket,e f, knotPoint,Z_add,add_assoc,add_comm, Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,
    slide,Level.warm,← mul_assoc (perm _) l.wave,wave_translate,ctrl_diagonal,test_eq]
  simp only [mul_assoc,ctrl_mul,coat_scalar,smul_mul_assoc,one_mul,
    ← h.unroll w _ _ (d f),relative,Matrix.mul_nonsing_inv_cancel_left _ _ (h.base_det w _),
    old_shift]

def fringe : l.Fringe τ β w C where
  sq := normalizationRoot τ β
  m := l.normalizedBlock τ β w
  branch := h.branch
  nz _ := h.nz
  root := h.root
  sq_bound _ d := (h.length d).2.trans h.two
  white hp _ _ := l.white _ _ w hp _
  rel := h.unroll w
  small p := ⟨h.zero w p, h.tiny_holo w p, fun z m =>
    ⟨h.tiny_det w p z m,h.tiny_bound w p z m⟩⟩
  hot := h.warm l w
  success n ζ k hk hr m := by
    intro δ t
    have small f : ‖δ f‖ ≤ holeRadius 2 k := by rw [← dist_eq_norm]; exact m f
    have d f := mem_ball_zero_iff.mpr ((small f).trans_lt hr)
    have eq := h.hit_eq w n ζ δ (fun f => (add_sub_cancel _ _).symm) d
    have test : l.Test t k C := h.hit_test δ d hk
    refine ⟨eq, test, ?_, fun f => (h.tight ((m f).trans hr.le)).1⟩
    refine ⟨h.one, Pi.isUnit_iff.mpr (fun _ => unit_of_unitary (perm_unitary _)),
      [fun _ => l.warm τ β w,l.test t, fun f => ctrl (fun p => l.normalizedBlock τ β w p (δ f))],
      by simpa using h.three, ?_, by simpa [mul_assoc,t] using eq⟩
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    refine ⟨⟨Pi.isUnit_iff.mpr (fun _ => (unit_of_unitary l.wave_unitary).mul
      (ctrl_unit (fun p => l.old_unit _ _ _ h.far))),.hot _ ((h.warm l w).mono ?_)⟩,
      test.factor _, ?_⟩
    · exact sq_le_sq' (by nlinarith [h.one]) (by nlinarith [h.one])
    · refine ⟨Pi.isUnit_iff.mpr (fun f => ctrl_unit (fun p => ?_)),.tiny _ (h.tiny_holo w)
        (h.zero w) (h.tiny_det w) (h.tiny_bound w) δ small hr⟩
      rw [Matrix.isUnit_iff_isUnit_det, h.tiny_det w _ _ (d _)]
      exact isUnit_one

end Tie

lemma soon {C} (hc : 1 ≤ C) : ∀ᶠ k in atTop, holeRadius 2 k < C⁻¹ := by
  filter_upwards [hole_small 2 C (by norm_num)] with k h
  rw [← one_div,lt_div_iff₀ (by positivity)]
  linarith

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
