module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Navigation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Glint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.KernelControl

/-!
# The mixed estimate on levels

We transport glints along beams, calculating the kernel bound using
echoes at their destination. At near-identity translations and sufficiently
thin slots the output vector approximates the input. This uses upper
semicontinuity at just the plus test.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ED ArithmeticIntersections Arith Glint TimeGroup Forms _root_.Topology Filter
open scoped InnerProductSpace

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [Division] [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]
  {L M : T.Level}

abbrev ambientScalar (B : Base) : B.k →+* B.R.k := RingHom.id _

abbrev realizeGlint (x : Glint L.scalarHom) : Glint (ambientScalar B) :=
  x.map L.realizeM L.realizeBeam.between

abbrev trGlint (x : Glint L.scalarHom) (z : L.Z) := x.map (trM z) (trBetween z)

variable [SecondCountableTopology T.K] [L.CoreScores]

/-- Vector read at a brief. -/
def image (x : Brief L.scalarHom) : L.St := L.route x.act x.pt

abbrev flash (x : Glint L.scalarHom) : L.St := image x.toBrief

/-- Flash error estimate. -/
def haze (x : Glint L.scalarHom) : ℝ :=
  x.cost - ‖flash x‖^2 + 3/2 * x.slack

variable [Points.HeightAPI B.k] [L.Stable] [L.Routes]

lemma norm_image_sq_le {x : Brief L.scalarHom} (hx : x.Good) : ‖image x‖^2 ≤ x.cost :=
  L.route_echo.bound hx _

lemma norm_flash_sq_le {x : Glint L.scalarHom} (hx : x.Good) : ‖flash x‖^2 ≤ x.cost :=
  norm_image_sq_le hx.brief

lemma haze_nonneg {x : Glint L.scalarHom} (hx : x.Good) (hs : 0 ≤ x.slack) : 0 ≤ haze x :=
  add_nonneg (sub_nonneg.mpr (norm_flash_sq_le hx)) (by positivity)

lemma flash_tr [L.Zoom] {x : Glint L.scalarHom} (hx : x.Good) (z : L.Z) :
    flash (trGlint x z) = L.stPull z (flash x) := route_tr hx.brief z _

variable [M.CoreScores] [M.Stable] [M.Routes]
  [Signal.Prices (ambientScalar B)] [T.CoherentSt]

attribute [local instance] InnerProductSpace.complexToReal

lemma both_realize (h : L ≤ M) {x : Glint L.scalarHom} {y : Glint M.scalarHom}
    (hx : x.Good) (hy : y.Good) (neg) :
    (realizeGlint x).both (realizeGlint y).toBrief neg =
      2 * (x.cost + y.cost +
        (if neg then -2 else 2) * ⟪stIncl h (flash x), flash y⟫_ℝ) := by
  rw [Brief.both, hx.cost_map L.realizeBeam, hy.cost_map M.realizeBeam, one_mul, one_mul]
  erw [← cross_realize h hx.brief hy.brief x.pt y.pt]
  rfl

variable [ForkLaw (ambientScalar B)]

lemma estimate_realize (h : L ≤ M) {neg} {τ : Mix.Test neg}
    {x : Glint L.scalarHom} {y : Glint M.scalarHom}
    (hx : x.Good) (hy : y.Good) (px : x.Pass τ) (py : y.Pass τ) :
    τ.rank (realizeGlint x).D (realizeGlint y).D = x.rank * y.rank ∧
    ∃ k, ForkEstimate (x.rank * y.rank) k (τ.degree (realizeGlint x).D (realizeGlint y).D)
      (x.slope 0 + y.slope 0 - 2 * (x.cost + y.cost +
        (if neg then -2 else 2) * ⟪stIncl h (flash x), flash y⟫_ℝ))
      x.slack y.slack := by
  obtain ⟨hr,k,hk⟩ := ForkLaw.fork (hx.map L.realizeBeam) (hy.map M.realizeBeam)
    (px.map _) (py.map _)
  rw [x.rank_map L.realizeBeam, y.rank_map M.realizeBeam, one_mul, one_mul] at hr hk
  erw [both_realize h hx hy] at hk
  rw [hx.slack_map L.realizeBeam, hy.slack_map M.realizeBeam, hx.slope_map L.realizeBeam,
    hy.slope_map M.realizeBeam] at hk
  simp only [one_mul, add_zero] at hk
  exact ⟨hr, k, hk⟩

private def intercept (x : Glint L.scalarHom) := x.slope 0 - 2*x.cost

private def ceiling (x : Glint L.scalarHom) :=
  2 * intercept x - 4 * ‖flash x‖^2 + x.slack

private def error (x : Glint L.scalarHom) (ceiling' c : ℝ) :=
  c*x.cost + ‖flash x‖^2 +
    (ceiling' - (c+1)*(intercept x - x.slack))/2

variable {x : Glint L.scalarHom} {τ : Mix.Test false}
  (hx : x.Good) (px : x.Pass τ)

include hx px

private lemma via (h : M ≤ L) {r c b} {m}
    (g : Beam L.scalarHom M.scalarHom m r c b) :
    τ.rank (kernelVia m x.D) (realizeGlint x).D = r*x.rank^2 ∧
    ∃ k, ForkEstimate (r*x.rank^2) k (τ.degree (kernelVia m x.D) (realizeGlint x).D)
      ((c+1)*intercept x + b - 4 * ⟪stIncl h (flash (x.map m g.between)), flash x⟫_ℝ)
      (c*x.slack) x.slack := by
  obtain ⟨hr,k,hk⟩ := estimate_realize h (hx.map g) hx (px.map _) px
  have he : kernelVia m x.D = (realizeGlint (x.map m g.between)).D :=
    hx.post_seq m M.realizeM
  rw [x.rank_map g, mul_assoc, ← sq] at hr hk
  rw [he]
  refine ⟨hr,k,?_⟩
  rw [hx.slope_map g, hx.cost_map g, hx.slack_map g] at hk
  simp only [Bool.false_eq_true, ↓reduceIte] at hk
  convert hk using 1
  unfold intercept
  ring

private lemma via_dist (h : M ≤ L) {r c b} {m}
    (g : Beam L.scalarHom M.scalarHom m r c b) {d : ℝ}
    (ceil : τ.degree (kernelVia m x.D) (realizeGlint x).D ≤ ↑(r * (x.rank^2*b + x.rank^2*d))) :
    dist (stIncl h (flash (x.map m g.between))) (flash x) ^ 2 ≤ error x d c := by
  obtain ⟨-,k,hk,eq,hlo,-⟩ := via hx px h g
  have ku : k ≤ b+d := by
    rw [eq, EReal.coe_le_coe_iff, ← mul_add, ← mul_assoc] at ceil
    exact le_of_mul_le_mul_left ceil hk
  have hn := norm_flash_sq_le (hx.map g)
  rw [hx.cost_map g] at hn
  rw [dist_eq_norm, norm_sub_sq_real, norm_stIncl, error]
  linarith only [ku, hlo, hn]

variable [L.Zoom]

private lemma rank_tr (z : L.Z) :
    τ.rank (kernelTr x.D z) (realizeGlint x).D = x.rank^2 :=
  (via hx px le_rfl (trBeam z)).1.trans (one_mul _)

private lemma tr_one :
    τ.degree (kernelTr x.D 1) (realizeGlint x).D ≤ ↑(x.rank^2 * ceiling x) := by
  obtain ⟨-,k,-,eq,-,hup⟩ := via hx px le_rfl (trBeam 1)
  erw [eq]
  rw [EReal.coe_le_coe_iff, one_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  erw [stIncl_rfl, flash_tr hx, stPull_one, real_inner_self_eq_norm_sq, scale_one] at hup
  rw [ceiling]
  linarith only [hup]

variable (ctrl : T.KernelControl)
include ctrl

private lemma tr_near {D} (hD : haze x < D) :
    ∃ d, (∀ᶠ c in 𝓝 1, error x d c < D) ∧
      ∀ᶠ z in 𝓝 1, τ.degree (kernelTr x.D z) (realizeGlint x).D ≤ ↑(x.rank^2*d) := by
  let d := ceiling x + (D - haze x)
  refine ⟨d, ?_, ?_⟩
  · have h : Continuous (error x d) := by unfold error; fun_prop
    apply h.continuousAt.eventually (gt_mem_nhds _)
    dsimp [d, error, ceiling]
    unfold haze at *
    linarith only [hD]
  · have h : τ.degree (kernelTr x.D 1) (realizeGlint x).D < ↑(x.rank^2*d) := by
      apply lt_of_le_of_lt (tr_one hx px)
      rw [EReal.coe_lt_coe_iff]
      exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (sub_pos.mpr hD)) (pow_pos hx.pos _)
    exact (ctrl.usc _ τ _ _ 1 _ h).mono fun _ => le_of_lt

theorem flash_near {D} (hD : haze x < D) :
    ∀ᶠ z in 𝓝 1, dist (L.stPull z (flash x)) (flash x) ^ 2 < D := by
  obtain ⟨d, he, h⟩ := tr_near hx px ctrl hD
  have hc : Tendsto (scale : L.Z → ℝ) (𝓝 1) (𝓝 1) := by
    simpa using continuous_scale.tendsto (1 : L.Z)
  filter_upwards [hc.eventually he, h] with z hz hz'
  apply lt_of_le_of_lt _ hz
  rw [← flash_tr hx, ← stIncl_rfl (flash (trGlint x z))]
  apply via_dist hx px le_rfl (trBeam z)
  simpa using hz'

omit hx px

variable [∀ L : T.Level, L.CoreScores] [∀ L : T.Level, L.Stable] [∀ L : T.Level, L.Routes]
  [(full : T.Level).Zoom]

theorem flash_lie {x : Glint (full : T.Level).scalarHom} (hx : x.Good) (px : x.Pass τ)
    {D} (hD : haze x < D) :
    ∃ (q : LieQuotient T.K) (v : (lie q).St),
      dist (stIncl (le_full _) v) (flash x) ^ 2 < D := by
  obtain ⟨d, he, h⟩ := tr_near hx px ctrl hD
  obtain ⟨ε, he, hd⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨q, m, r, c, b, beam, hc, thin⟩ := ctrl.thin h he
  refine ⟨q, flash (x.map m beam.between), ?_⟩
  rw [← Real.dist_eq] at hc
  apply lt_of_le_of_lt _ (hd hc)
  apply via_dist hx px (le_full _) beam
  exact thin _ τ _ _ _ _ (rank_tr hx px) (via hx px (le_full _) beam).1 (fun _ hz => hz)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
