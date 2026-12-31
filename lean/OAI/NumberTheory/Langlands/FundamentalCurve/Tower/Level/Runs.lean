module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Afterimage
public import OAI.NumberTheory.Langlands.ED.FrameWalk

/-!
# Factorial runs and consequences for continuity and density

We assume here:

* density of efficient briefs,
* the glint construction along factorials (`HasRuns`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ED ArithmeticIntersections Arith TimeGroup Forms _root_.Topology Filter

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K] [Division] [Algebra K0 B.k]
  [Points B.k] [Points.FramesAPI B.k] {L : T.Level} [L.CoreScores]

variable (L) in
/-- Dense efficient briefs, rank one. -/
def DenseBrief : Prop :=
  ∀ (v : L.St) {ε : ℝ}, 0 < ε → ∃ x : Brief L.scalarHom,
    x.Good ∧ x.rank = 1 ∧ dist (image x) v < ε ∧ x.cost - ‖image x‖^2 < ε

/-- A glint run for a brief with controlled slope errors. -/
structure Run (x : Brief L.scalarHom) (δ : ℝ) (g : ℕ → Glint L.scalarHom) : Prop where
  good (n) : (g n).Good
  rank (n) : (g n).rank = x.rank
  cost (n) : (g n).cost = (n.factorial:ℝ)^2 * x.cost
  flash_eq (n) : flash (g n) = (n.factorial : ℂ) • image x
  base (n) : (g n).D 0 = (g 0).D 0
  slope (W) : ∀ᶠ n in atTop,
    |(g n).slope W - (g n).slope 0 - (W.unary : ℝ) * (g n).cost| ≤
      (n.factorial:ℝ)^2 * |(W.unary : ℝ)| * δ
  integral {U W} (a : Division.Arrow U W) : ∀ᶠ n in atTop, (g n).Integral a

variable (L) in
def HasRuns : Prop := ∀ {x : Brief L.scalarHom} (_ : x.Good) {δ : ℝ},
  0 < δ → ∃ g, Run x δ g

namespace Run

variable {x : Brief L.scalarHom} {g} {δ} (hg : Run x δ g)
include hg

lemma pass {neg} (τ : Mix.Test neg) : ∀ᶠ n in atTop, (g n).Pass τ := by
  have h : ∀ᶠ n in atTop, ∀ a i, (g n).Integral (τ.f a i) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => hg.integral _
  have h' : ∀ᶠ n in atTop, ∀ i a, (g n).Integral (τ.g i a) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => hg.integral _
  filter_upwards [h, h'] with n u v using ⟨u,v⟩

lemma slack : ∀ᶠ n in atTop, |(g n).slack| ≤ (n.factorial:ℝ)^2 * 4 * δ := by
  have e : (Mix.four.unary : ℝ) = 4 := by
    rw [Mix.four_diag, Width.unary]
    norm_num [Width.diag]
    change ((4:ℚ):ℝ) = 4
    norm_num
  simpa only [Glint.slack, e, show |(4:ℝ)|=4 by norm_num] using hg.slope Mix.four

end Run

lemma HasRuns.pick (hr : L.HasRuns) {x : Brief L.scalarHom} (hx : x.Good)
    {neg} (τ : Mix.Test neg) {D} (hD : x.cost - ‖image x‖^2 < D) :
    ∃ (y : Glint L.scalarHom) (a : ℂ),
      y.Good ∧ y.Pass τ ∧ a ≠ 0 ∧ flash y = a • image x ∧ haze y < ‖a‖^2 * D := by
  let δ := (D - (x.cost - ‖image x‖^2))/7
  have hp : 0 < δ := by unfold δ; linarith
  obtain ⟨g,hg⟩ := hr hx hp
  obtain ⟨n,p,s⟩ := ((hg.pass τ).and hg.slack).exists
  refine ⟨g n, n.factorial, hg.good n, p, by exact_mod_cast n.factorial_pos.ne',
    hg.flash_eq n, ?_⟩
  rw [haze, hg.cost, hg.flash_eq, norm_smul, Complex.norm_natCast]
  calc
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_le.mp s).2 (by norm_num))
    _ = (n.factorial:ℝ)^2 * (D - δ) := by unfold δ; ring
    _ < _ := mul_lt_mul_of_pos_left (sub_lt_self _ hp) (pow_pos (by positivity) _)


variable [Points.HeightAPI B.k] [Division.Laws]
  [L.Stable] [L.Routes] [L.Zoom]
  [Signal.Prices (ambientScalar B)] [ForkLaw (ambientScalar B)] [T.CoherentSt]
  (ctrl : T.KernelControl)

include ctrl

lemma image_near (hr : L.HasRuns) {x : Brief L.scalarHom} (hx : x.Good)
    {D} (hD : x.cost - ‖image x‖^2 < D) :
    ∀ᶠ z in 𝓝 1, dist (L.stPull z (image x)) (image x) ^ 2 < D := by
  obtain ⟨τ⟩ := Mix.exists_test false
  obtain ⟨y,a,hy,py,ha,he,hh⟩ := hr.pick hx τ hD
  filter_upwards [flash_near hy py ctrl hh] with z hz
  rw [he, map_smul, dist_smul₀, mul_pow] at hz
  exact lt_of_mul_lt_mul_of_nonneg_left hz (sq_nonneg _)

variable (hr : L.HasRuns) (hd : L.DenseBrief)
include hr hd

theorem stPull_near (v : L.St) :
    Tendsto (fun z => L.stPull z v) (𝓝 1) (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := min (ε/4) ((ε/4)^2)
  have e : 0 < δ := by unfold δ; positivity
  obtain ⟨x,hx,-,h₁,h₂⟩ := hd v e
  have f : Continuous (fun z : L.Z => √(scale z)) := continuous_scale.sqrt
  have fh : ∀ᶠ z : L.Z in 𝓝 1, √(scale z) < 2 :=
    (f.tendsto 1).eventually (gt_mem_nhds (by simp))
  filter_upwards [image_near ctrl hr hx (h₂.trans_le (min_le_right ..)), fh] with z hz hz'
  have h₃ := h₁.trans_le (min_le_left ..)
  calc
    _ ≤ _ := dist_triangle4 (L.stPull z v) (L.stPull z (image x)) (image x) v
    _ < 2 * (ε/4) + ε/4 + ε/4 := by
      refine add_lt_add (add_lt_add ?_ (lt_of_pow_lt_pow_left₀ _ (by positivity) hz)) h₃
      rw [dist_eq_norm, ← map_sub, norm_stPull, ← dist_eq_norm, dist_comm]
      exact mul_lt_mul'' hz' h₃ (Real.sqrt_nonneg _) dist_nonneg
    _ = _ := by ring

theorem stPull_cont (v : L.St) : Continuous fun z => L.stPull z v := by
  rw [continuous_iff_continuousAt]
  intro z
  have h : Tendsto (fun w => z⁻¹*w) (𝓝 z) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := z⁻¹)).mul (continuous_id.tendsto z)
  have hh := (stPull_near ctrl hr hd (L.stPull z v)).comp h
  simpa [ContinuousAt, Function.comp_def, ← stPull_mul] using hh

theorem stLeft_cont (v : L.St) : Continuous fun z => L.stLeft z v :=
  (Complex.continuous_ofReal.comp continuous_scale.sqrt).smul ((stPull_cont ctrl hr hd v).comp continuous_inv)

omit hr hd

variable [∀ L : T.Level, L.CoreScores] [∀ L : T.Level, L.Stable] [∀ L : T.Level, L.Routes]
  [(full : T.Level).Zoom]
  (rf : (full : T.Level).HasRuns) (df : (full : T.Level).DenseBrief)

include rf df

local notation "F" => (full : T.Level)

theorem dense_lie :
    Dense {v : (F).St | ∃ (q : LieQuotient T.K) (w : (lie q).St), stIncl (le_full _) w = v} := by
  intro v
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ := min (ε/2) ((ε/2)^2)
  have e : 0 < δ := by unfold δ; positivity
  obtain ⟨x,hx,-,h₁,h₂⟩ := df v e
  obtain ⟨τ⟩ := Mix.exists_test false
  obtain ⟨y,a,hy,py,ha,he,hh⟩ := rf.pick hx τ (h₂.trans_le (min_le_right ..))
  obtain ⟨q,w,hw⟩ := flash_lie ctrl hy py hh
  let w' := a⁻¹ • w
  refine ⟨stIncl (le_full _) w', ⟨q,w',rfl⟩, ?_⟩
  rw [dist_comm]
  rw [he, ← smul_inv_smul₀ ha w, map_smul, dist_smul₀, mul_pow] at hw
  have hz := lt_of_mul_lt_mul_of_nonneg_left hw (sq_nonneg _)
  calc
    _ ≤ _ := dist_triangle _ (image x) _
    _ < ε/2 + ε/2 := add_lt_add (lt_of_pow_lt_pow_left₀ _ (by positivity) hz)
      (h₁.trans_le (min_le_left ..))
    _ = _ := by ring

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
