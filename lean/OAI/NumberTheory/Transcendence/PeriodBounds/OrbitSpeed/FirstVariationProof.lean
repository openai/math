module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.VariationLower
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.VariationUpper


noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

open Filter NormedSpace OAI.NumberTheory.Transcendence.Schanuel CAT SurfaceEnergy
open scoped Topology Matrix.Norms.Frobenius Cabin

namespace Weigh

local notation "R" => 𝓝[>] (0 : ℝ)

lemma wind_lim (δ n l : ℝ) :
    Tendsto (fun u => tailwind δ n l u / u^2) R (𝓝 (2*l*δ + l^2*n)) := by
  have s : Tendsto (fun u => Real.sin u / u) R (𝓝 1) := by
    simpa [div_eq_inv_mul] using (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
  have c : Tendsto Real.cos R (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using Real.continuous_cos.tendsto 0)
  have h := ((s.pow 2).const_mul (2*l*δ)).add <|
    (((s.mul c).pow 2).const_mul 2 |>.sub (s.pow 2)).const_mul (l^2*n)
  norm_num at h
  refine h.congr (fun u => ?_)
  unfold tailwind across along
  ring

lemma trap {δ n k : ℝ} (f : ℝ → ℝ)
    (h : ∀ l b : ℝ, (∃ᶠ t in R, l * f t ≤ b) →
      ∀ u, tailwind δ n l u ≤ u^2 * (l^2*n + 2*k + 2*b)) :
    Tendsto f R (𝓝 δ) := by
  have q (l : ℝ) : ∀ᶠ t in R, l*δ - k - 1 < l * f t := by
    by_contra! v
    have g := h l _ v
    have e := le_of_tendsto (wind_lim δ n l) (b := l^2*n + 2*k + 2*(l*δ-k-1)) (by
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      rw [div_le_iff₀ (sq_pos_of_pos hu),mul_comm]
      exact g u)
    linarith only [e]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let L := (|k|+1)/ε
  have pos : 0 < L := by unfold L; positivity
  have e : L*ε = |k|+1 := div_mul_cancel₀ _ hε.ne'
  filter_upwards [q L, q (-L)] with t h₁ h₂
  rw [Real.dist_eq]
  suffices L * |f t - δ| < L * ε from (mul_lt_mul_iff_right₀ pos).mp this
  rw [e, ← abs_of_pos pos, ← abs_mul,abs_lt]
  constructor <;> linarith only [h₁,h₂,le_abs_self k]

lemma torque_term (z : ℂ) (hz : z = 1 ∨ z = Complex.I) :
    skewPart z * hermPart z - hermPart z * skewPart z = (1/2:ℝ) • signature := by
  have e (z : ℂ) : skewPart z * hermPart z - hermPart z * skewPart z =
      (1/2:ℝ) • (l 1 0 z * star (l 1 0 z) - star (l 1 0 z) * l 1 0 z) := by
    rw [skewPart,sub_mul,mul_sub,sub_sub_sub_cancel_right,hermPart,mul_smul_comm,smul_mul_assoc,
      ← smul_sub,mul_add,add_mul,add_sub_add_left_eq_sub]
  rw [e,star_l10]
  rcases hz with rfl|rfl <;> {
    simp [l_eq,two_mul,signature_eq]
    ext (_|_) (_|_) : 2 <;> simp [twoByTwo]
  }

lemma torque_eq : torque = signature := by
  dsimp only [torque]
  rw [torque_term 1 (.inl rfl),torque_term Complex.I (.inr rfl),← add_smul]
  norm_num

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [Cabin] {T : Therm}
  {a b c w : ComplexState A T Unit}

lemma signature_der {s da db : ℝ}
    (ha : HasDerivAt (fun r => dist (w.dial r) a ^ 2) da s)
    (hb : HasDerivAt (fun r => dist (w.dial r) b ^ 2) db s) :
    HasDerivAt (fun t => dist ((pair (w.dial s) (w.dial s)).wire (slide t)) (pair a b) ^ 2)
      (-(da - db)) 0 := by
  simp_rw [slide,signature_pair,dist_pair, ← StateSpace.dial_add,
    show ∀ t, t + s = s + t from fun _ => add_comm _ _,
    ← sub_eq_add_neg]
  rw [show -(da - db) = -da + db by ring]
  rw [← sub_zero s] at ha
  rw [← add_zero s] at hb
  exact (ha.comp_const_sub s 0).add (hb.comp_const_add s 0)

section
variable {P : PairGauge}
omit [A.FlagInterpolation] [A.Fold] [Cabin] in
lemma alt_mix :
    altContrast P a b = contrast P true a b - contrast P false a b := by
  simp [altContrast,contrast,alternatingPart,PairGauge.X,PairGauge.Y,bare]
  ring

lemma outer_cross [MeshCosts.CuspComparison.{1}] [MeshCosts.Scale.{1,1}] (h : Edge a b) {B D} (hB : Appraisal B)
    (f : Formula general glCoord (pair a b) B D) :
    D.b (l 1 0 1) (l 0 1 Complex.I) = D.b (l 0 1 1) (l 1 0 Complex.I) := by
  have fix : (pair a b).wire quarter = pair a b :=
    phase_fix h.1 h.2.1 (by simp) (by simp)
  have back : SemiconjBy quarter (l 0 1 Complex.I) (-l 0 1 1) := by
    simp [SemiconjBy,neg_mul,quarter,split_eq,l_eq,two_mul]
    ext (_|_) (_|_) : 2 <;> simp [twoByTwo]
  have e := f.bill_wire f hB quarter_ok fix (quarter_axis 1 0) back
  rw [Dial.bill,Dial.bill,
      f.square_wire f hB quarter_ok fix (quarter_axis 1 0),
      f.square_wire f hB quarter_ok fix back,
      add_right_inj] at e
  rw [← e,map_neg]
  have alt := D.alt (l 1 0 Complex.I + l 0 1 1)
  simp [D.alt] at alt
  linarith only [alt]

variable [A.Spry]

lemma alt_read (p : Matches P) (h : Edge a b) {B D} (hB : Appraisal B)
    (f : Formula general glCoord (pair a b) B D) (r s : ℝ) :
    alternatingPart P a b r s = D.b (l r s 1) (l r s Complex.I) := by
  rw [alternatingPart,match_M p h hB f.bill,probe,Dial.bill,
    ← h.read_sq f, ← h.read_sq f]
  exact add_sub_cancel_left _ _

end

variable [A.Spry] [MeshCosts.CuspComparison.{1}] [MeshCosts.Scale.{1,1}] [Meter] [Laws] {P : PairGauge}
  (sp : UnitaryActionLaws) (p : Matches P)
include sp p

lemma upper (h : Edge a b) (k : Edge c c) (full : Bool) (l u β : ℝ)
    (t : unitInterval) (ht : 0 < (t:ℝ))
    (v : l * (contrast P full (walk c a t) (walk c b t) / t) ≤ β) :
    sway (chord (pair c c) (pair a b) t) (rot l u t) ^ 2 / (t:ℝ)^2 ≤
      u^2 * (l^2 * slack (walk c a t) (walk c b t) +
        2 * bump l t ^ 2 * psq a b spin + 2 * bump l t * β) := by
  rw [walkI,walkI] at v ⊢
  have f := domains.edge.convex k h t
  rw [div_le_iff₀ (sq_pos_of_pos ht),pair_chord,mul_assoc]
  refine (f.exp_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  refine (f.ceiling p sp _ _ full).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ ht] at v
  have : 0 ≤ bump l t := Real.sqrt_nonneg _
  linear_combination 2 * bump l t * t * v + 2 * bump l t ^ 2 * h.spin_le k t

lemma response (h : Edge a b) (k : Edge c c) {δ : ℝ}
    (η : HasDerivAt (fun t => dist ((pair c c).wire (slide t)) (pair a b) ^ 2) δ 0)
    (full : Bool) :
    HasDerivWithinAt (fun t => contrast P full (walk c a t) (walk c b t)) δ (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left]
  have z (x) : walk c x 0 = c := by simpa using walkI c x 0
  simp_rw [show slope (fun t => contrast P full (walk c a t) (walk c b t)) 0 =
      (fun t => contrast P full (walk c a t) (walk c b t) / t) from
    funext (by intro t; simp [slope_def_field,z,k.contrast_diag p sp])]
  apply trap (n := psq c c cross) (k := psq a b spin)
  intro l β v u
  obtain ⟨f,lo,test⟩ := floor sp k η l u
  have lim : Tendsto (fun t => slack (walk c a t) (walk c b t)) R
      (𝓝 (psq c c cross)) := by
    refine (h.slack_lim k).comp (f := Set.projIcc 0 1 zero_le_one)
      (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    simpa using (continuous_projIcc (h := zero_le_one)).tendsto (0:ℝ)
  have s : Tendsto (bump l) R (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by rw [← bump_zero l]; exact (bump_der l).continuousAt)
  have hi := (((lim.const_mul (l^2)).add (((s.pow 2).const_mul 2).mul_const (psq a b spin))).add
    ((s.const_mul 2).mul_const β)).const_mul (u^2)
  simp only [one_pow,mul_one] at hi
  refine le_of_tendsto_of_tendsto_of_frequently lo hi
    ((v.and_eventually (Ioo_mem_nhdsGT zero_lt_one)).mono ?_)
  rintro t ⟨j,t0,t1⟩
  exact (test ⟨t,t0.le,t1.le⟩ t0 t1).trans (upper sp p h k full l u β _ t0 j)

lemma first : FirstVariationAt (A := A) (t := T) P where
  walk_def := walkI
  variation _ h k _ _ ha hb :=
    ⟨ha.sub hb,response sp p h k (signature_der ha hb) true⟩

lemma second : FirstVariationEstimates (A := A) (t := T) P where
  finite h := h.line_finite
  readings h B D hB f r s :=
    ⟨fun v => (h.read_sq f v).symm, alt_read p h hB f r s⟩
  separated h B D hB f := by
    refine ⟨h.bare_term f (.inl rfl), h.bare_term f (.inr rfl), ?_⟩
    rw [altContrast,alt_read p h hB f,alt_read p h hB f]
    simp only [skewPart,hermPart,star_l10,map_smul,map_add,map_sub,smul_apply,add_apply,sub_apply,
      smul_eq_mul,outer_cross h hB f]
    constructor <;> ring
  vanish h :=
    ⟨h.bare_diag, by rw [alt_mix,h.contrast_diag p sp,h.contrast_diag p sp,sub_self]⟩
  action a b u := by rw [torque_eq,signature_pair]
  variation _ h k _ _ ha hb := by
    have x := signature_der ha hb
    have f := response sp p h k x
    rw [torque_eq]
    refine ⟨x, fun r => domains.edge.convex k h _, f false, ?_⟩
    simp_rw [alt_mix]
    simpa only [sub_self] using! (f true).sub (f false)

end Weigh

variable [Cabin] [MeshCosts.CuspComparison.{1}] [MeshCosts.Scale.{1,1}] [Meter] [Laws]

public theorem FirstVariation.of_prerequisites (sp : UnitaryActionLaws) : FirstVariation where
  atA p := Weigh.first sp p

public theorem Torque.of_prerequisites (sp : UnitaryActionLaws) : Torque where
  matrix := Weigh.torque_eq
  single z hz := by
    dsimp only
    rw [Weigh.torque_eq,smul_mul_assoc,mul_smul_comm, ← smul_sub,
      Weigh.torque_term z hz, smul_smul]
    norm_num
  atA p := Weigh.second sp p

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
