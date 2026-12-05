module

public import OAI.Yamabe.Surgery.ToricCorner.PitchProperties
import OAI.Yamabe.Surgery.ToricCorner.PitchFunctions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace OAI

/-!
# Existence of schedules

Transfer the clamped and paused graph from depth coordinates to seam width
as a function of transverse momentum. See Graph for the moving pause.
All estimates are uniform in the product-depth threshold, including beyond
both ends of the sweep.
-/

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Yamabe.Surgery.ToricCorner
namespace PitchProfile

/-- Depth, with irrelevant convention on the nonpositive axis. -/
def time (S R y : ℝ) : ℝ := if 0 < y then -Real.log y / R else S

variable {S R : ℝ}

lemma thin_time (S) (hR : 0 < R) {y} (hy : 0 < y) : thin R (time S R y) = y := by
  rw [time, ite_eq_left hy, thin, neg_mul, div_mul_cancel₀ _ hR.ne', neg_neg, Real.exp_log hy]

lemma time_formula {y} (hy : 0 < y) :
    time S R =ᶠ[𝓝 y] fun z => -Real.log z / R := by
  filter_upwards [eventually_gt_nhds hy] with z hz
  rw [time, ite_eq_left hz]

lemma time_deriv {y} (hy : 0 < y) :
    HasDerivAt (time S R) (-y⁻¹ / R) y :=
  ((Real.hasDerivAt_log hy.ne').neg.div_const R).congr_of_eventuallyEq (time_formula hy)

lemma time_smooth {y} (hy : 0 < y) : ContDiffAt ℝ ∞ (time S R) y :=
  ((contDiffAt_id.log hy.ne').neg.div_const R).congr_of_eventuallyEq (time_formula hy)

structure ProfileParameters (S R : ℝ) (b : Bend) (p : PitchClass) where
  sLarge : 100 ≤ S
  rPos : 0 < R
  endpoints : ProfileEndpoints
  base : thin R endpoints.a = p.base S R
  center : thin R endpoints.c = b.scale * thin R S
  a_lower : 1 ≤ endpoints.a
  c_lower : S - 0.001 ≤ endpoints.c
  c_upper : endpoints.c ≤ S + 0.001
  start : endpoints.start = if p = .special then 0.61 * S else 0.996
  accel (D t) : ∃ z, HasDerivAt (endpoints.v D) z t ∧ |z| ≤ R

lemma plans (hS : 100 ≤ S) : ∀ᶠ R in atTop, ∀ b p, Nonempty (ProfileParameters S R b p) := by
  obtain ⟨K, hK⟩ := ProfileEndpoints.acceleration_bound
  have h1 : (1 : ℝ) < S := by linarith
  have hm : S - 0.001 < S := by linarith
  have hp : S < S + 0.001 := by linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop K,
    eventually_mul_thin_lt h1 3, eventually_mul_thin_lt hm 3, eventually_mul_thin_lt hp 2]
    with R hR hRK hbase hminus hplus
  intro b p
  have hb : 3 * thin R S ≤ p.base S R ∧ p.base S R ≤ thin R 1 := by
    cases p <;> simp [PitchClass.base, hbase.le]
  have hs : (1 : ℝ)/2 ≤ b.scale ∧ b.scale ≤ 3 := by
    cases b <;> norm_num [Bend.scale, Bend.d]

  let a := time S R (p.base S R)
  let c := time S R (b.scale * thin R S)
  have hlen := thin_pos R S
  have ha : thin R a = p.base S R := thin_time S hR (p.base_pos S R)
  have hc : thin R c = b.scale * thin R S := thin_time S hR
    (mul_pos ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hs.1) hlen)
  have hc3 : thin R c ≤ 3 * thin R S := hc.trans_le
    (mul_le_mul_of_nonneg_right hs.2 hlen.le)
  have hac : a ≤ c := (thin_strictAnti hR).le_iff_ge.mp ((hc3.trans hb.1).trans ha.ge)
  let r : ProfileEndpoints := ⟨a, c, hac, if p = .special then 0.61 * S else 0.996⟩
  refine ⟨⟨hS, hR, r, ha, hc, ?_, ?_, ?_, rfl, ?_⟩⟩
  · exact (thin_strictAnti hR).le_iff_ge.mp (ha.trans_le hb.2)
  · exact (thin_strictAnti hR).le_iff_ge.mp (hc3.trans hminus.le)
  · change c ≤ _
    apply (thin_strictAnti hR).le_iff_ge.mp
    rw [hc]
    exact le_trans (by linarith only [hplus]) (mul_le_mul_of_nonneg_right hs.1 hlen.le)
  · intro D t
    obtain ⟨z, hz, hz'⟩ := hK r D t
    exact ⟨z, hz, hz'.trans hRK⟩

namespace ProfileParameters
variable {b : Bend} {p : PitchClass} (P : ProfileParameters S R b p)

def width (D y : ℝ) : ℝ := thin R (P.endpoints.d D (time S R y))

lemma width_pos (D y) : 0 < P.width D y := thin_pos _ _

lemma start_lower : 0.996 ≤ P.endpoints.start := by
  rw [P.start]
  split <;> linarith [P.sLarge]

lemma start_upper : P.endpoints.start ≤ 0.61 * S := by
  rw [P.start]
  split <;> linarith [P.sLarge]

lemma late (D) {y} (hy : y ≤ thin R (0.9 * S)) :
    P.width D y = thin R P.endpoints.c ∧ P.endpoints.v D (time S R y) = 0 := by
  have ht : 0.9 * S ≤ time S R y := by
    by_cases hy' : 0 < y
    · exact (thin_strictAnti P.rPos).le_iff_ge.mp ((thin_time S P.rPos hy').trans_le hy)
    rw [time, ite_eq_right hy']
    linarith [P.sLarge]
  obtain ⟨hd, hv⟩ := P.endpoints.right D (t := time S R y)
    (by linarith [P.c_upper, P.a_lower, P.sLarge, P.start_upper])
  exact ⟨congrArg (thin R) hd, hv⟩

lemma early_aux (D) {y t} (ht : t ≤ P.endpoints.start - 0.0001) (hy : thin R t ≤ y) :
    P.width D y = p.base S R ∧ P.endpoints.v D (time S R y) = 0 := by
  have hy' := (thin_pos _ _).trans_le hy
  have ht' := (thin_strictAnti P.rPos).le_iff_ge.mp
    (hy.trans (thin_time S P.rPos hy').ge)
  obtain ⟨hd, hv⟩ := P.endpoints.left D (ht'.trans ht)
  exact ⟨(congrArg (thin R) hd).trans P.base, hv⟩

lemma early (D) {y} (hy : thin R 0.995 ≤ y) :
    P.width D y = p.base S R ∧ P.endpoints.v D (time S R y) = 0 :=
  P.early_aux D (by linarith [P.start_lower]) hy

lemma early_special (D) {y} (hp : p = .special) (hy : thin R (0.6 * S) ≤ y) :
    P.width D y = thin R 1 ∧ P.endpoints.v D (time S R y) = 0 := by
  subst p
  exact P.early_aux D (by rw [P.start, ite_eq_left rfl]; linarith [P.sLarge]) hy

lemma width_smooth : ContDiff ℝ ∞ (Function.uncurry P.width) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : 0 < z.2
  · have hd := P.endpoints.d_smooth.contDiffAt.comp z
      (contDiffAt_fst.prodMk ((time_smooth (S := S) (R := R) hz).comp z contDiffAt_snd))
    exact (hd.neg.mul contDiffAt_const).exp

  have hz' : z.2 < thin R (0.9 * S) := (not_lt.mp hz).trans_lt (thin_pos _ _)
  refine (contDiffAt_const (c := thin R P.endpoints.c)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd (eventually_lt_nhds hz')] with z' hz'
  exact (P.late z'.1 (le_of_lt hz')).1

lemma speed_eq (D y) : speed (P.width D) y = P.endpoints.v D (time S R y) := by
  by_cases hy : 0 < y
  · have hder : HasDerivAt (P.width D)
        (P.width D y * (-(P.endpoints.v D (time S R y) * (-y⁻¹ / R)) * R)) y :=
      ((((P.endpoints.d_deriv D _).comp y (time_deriv hy)).neg).mul_const R).exp
    rw [speed, hder.deriv]
    have := (P.width_pos D y).ne'
    have := P.rPos.ne'
    field_simp
  have hy' : y < thin R (0.9 * S) := (not_lt.mp hy).trans_lt (thin_pos _ _)
  have he : P.width D =ᶠ[𝓝 y] fun _ => thin R P.endpoints.c := by
    filter_upwards [eventually_lt_nhds hy'] with z hz
    exact (P.late D hz.le).1
  rw [speed, he.deriv_eq, deriv_const, mul_zero, zero_div, (P.late D hy'.le).2]

lemma speed_smooth : ContDiff ℝ ∞ (Function.uncurry fun D => speed (P.width D)) := by
  change ContDiff ℝ ∞ (fun z : ℝ × ℝ => speed (P.width z.1) z.2)
  simp_rw [P.speed_eq]
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : 0 < z.2
  · exact P.endpoints.v_smooth.contDiffAt.comp z
      (contDiffAt_fst.prodMk ((time_smooth hz).comp z contDiffAt_snd))
  have hz' : z.2 < thin R (0.9 * S) := (not_lt.mp hz).trans_lt (thin_pos _ _)
  refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd (eventually_lt_nhds hz')] with z' hz'
  exact (P.late z'.1 (le_of_lt hz')).2

lemma good (D) : ValidPitch (P.width D) where
  pos := P.width_pos D
  smooth := P.width_smooth.comp (contDiff_const.prodMk contDiff_id)
  speed_nonneg y := (P.endpoints.v_lower D _).trans (P.speed_eq D y).ge
  speed_le y := (P.speed_eq D y).trans_le ((P.endpoints.v_upper D _).trans (by norm_num))
  acceleration y := by
    have he : speed (P.width D) = P.endpoints.v D ∘ time S R := funext (P.speed_eq D)
    rw [he]
    by_cases hy : 0 < y
    · obtain ⟨z, hz, hbound⟩ := P.accel D (time S R y)
      have heq : y * (z * (-y⁻¹ / R)) = -(z / R) := by field_simp
      rw [(hz.comp y (time_deriv hy)).deriv, heq, abs_neg, abs_div, abs_of_pos P.rPos]
      exact (div_le_one P.rPos).mpr hbound
    have hy' : y < thin R (0.9 * S) := (not_lt.mp hy).trans_lt (thin_pos _ _)
    have hzero : P.endpoints.v D ∘ time S R =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds hy'] with x hx
      exact (P.late D hx.le).2
    rw [hzero.deriv_eq, deriv_const, mul_zero, abs_zero]
    exact zero_le_one

lemma left {D D'} (h : D ≤ -(10 * S)) (h' : D' ≤ -(10 * S)) :
    P.width D = P.width D' := by
  funext y
  rcases le_total (thin R 0.995) y with hy | hy
  · rw [(P.early D hy).1, (P.early D' hy).1]
  have ht : 0 ≤ time S R y := by
    by_cases hy' : 0 < y
    · exact le_trans (by norm_num : (0 : ℝ) ≤ 0.995)
        ((thin_strictAnti P.rPos).le_iff_ge.mp ((thin_time S P.rPos hy').trans_le hy))
    rw [time, ite_eq_right hy']
    linarith [P.sLarge]
  have hi : -(10 * S) ≤ 5 * (time S R y - 1) + P.endpoints.a - 4 * P.endpoints.start := by
    linarith [P.sLarge, P.start_upper, P.a_lower]
  exact congrArg (thin R) (P.endpoints.d_left (h.trans hi) (h'.trans hi))

lemma right {D D'} (h : 10 * S ≤ D) (h' : 10 * S ≤ D') :
    P.width D = P.width D' := by
  funext y
  rcases le_total y (thin R (0.9 * S)) with hy | hy
  · rw [(P.late D hy).1, (P.late D' hy).1]
  have hy' := (thin_pos _ _).trans_le hy
  have ht := (thin_strictAnti P.rPos).le_iff_ge.mp
    (hy.trans (thin_time S P.rPos hy').ge)
  have hi : 5 * (time S R y + 1) + P.endpoints.a - 4 * P.endpoints.start ≤ 10 * S := by
    linarith [P.sLarge, P.start_lower, P.endpoints.ac, P.c_upper]
  exact congrArg (thin R) (P.endpoints.d_right (hi.trans h) (hi.trans h'))

lemma lower (D y) : thin R (S + 0.001) ≤ P.width D y :=
  (thin_strictAnti P.rPos).antitone ((P.endpoints.d_upper D _).trans P.c_upper)

lemma upper (D y) : P.width D y ≤ thin R 1 :=
  (thin_strictAnti P.rPos).antitone (P.a_lower.trans (P.endpoints.d_lower D _))

lemma active {D y} (hne : speed (P.width D) y ≠ 0) :
    thin R (0.9 * S) < y ∧ y < thin R 0.995 ∧
    (p = .special → y < thin R (0.6 * S)) := by
  rw [P.speed_eq] at hne
  exact ⟨lt_of_not_ge fun hy => hne (P.late D hy).2,
    lt_of_not_ge fun hy => hne (P.early D hy).2,
    fun hp => lt_of_not_ge fun hy => hne (P.early_special D hp hy).2⟩

lemma narrow_depth (hp : p ≠ .special) (D t) :
    P.endpoints.c ≤ P.endpoints.d D t ∨ 0.001 + t ≤ P.endpoints.d D t := by
  rcases min_le_iff.mp (P.endpoints.ramp_lower D t) with hc | hr
  · exact Or.inl hc
  right
  rw [P.start, ite_eq_right hp] at hr
  linarith [P.a_lower, P.endpoints.d_lower D t]

lemma narrow (hp : p ≠ .special) (D y) :
    P.width D y ≤ thin R 0.001 * max (thin R (S - 0.01)) y := by
  by_cases h : 0.001 + (S - 0.01) ≤ P.endpoints.d D (time S R y)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (thin_pos R 0.001).le)
    rw [← thin_add]
    exact (thin_strictAnti P.rPos).antitone h
  rcases P.narrow_depth hp D (time S R y) with hc | ht
  · exfalso
    linarith [P.c_lower]
  have hy : 0 < y := by
    by_contra hn
    rw [time, ite_eq_right hn] at h ht
    linarith
  have hle := (thin_strictAnti P.rPos).antitone ht
  rw [thin_add, thin_time S P.rPos hy] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (thin_pos _ _).le)

lemma spec : PitchConditions S R b p P.width where
  left := P.left
  right := P.right
  good := P.good
  smooth := P.width_smooth
  smooth_speed := P.speed_smooth
  center hy := (P.late _ hy).1.trans P.center
  base hy := (P.early _ hy).1
  special hp hy := (P.early_special _ hp hy).1
  le := P.upper
  deep {D y} hp := by
    subst p
    exact ((thin_strictAnti P.rPos).antitone (P.endpoints.d_lower D _)).trans P.base.le
  narrow hp := P.narrow hp _ _
  active := P.active
  slack {D y} hne := by
    have hy := (thin_pos _ _).trans (P.active hne).1
    have he : y * P.width D y = thin R (time S R y + P.endpoints.d D (time S R y)) := by
      rw [thin_add, thin_time S P.rPos hy]
      rfl
    rw [he, (thin_strictAnti P.rPos).le_iff_ge, (thin_strictAnti P.rPos).le_iff_ge]
    rw [P.speed_eq] at hne
    exact P.endpoints.slack hne
  max_depth {D y} hne := by
    have hy := (P.active hne).1
    refine le_trans ?_ (mul_le_mul hy.le (P.lower D y) (thin_pos _ _).le
      ((thin_pos _ _).trans hy).le)
    rw [← thin_add]
    exact (thin_strictAnti P.rPos).antitone (by linarith [P.sLarge])
  min_depth {D y} hne := by
    refine (mul_le_mul (P.active hne).2.1.le (P.upper D y)
      (P.width_pos _ _).le (thin_pos _ _).le).trans ?_
    rw [← thin_add, show (0.995 : ℝ) + 1 = 1.995 by norm_num]

end ProfileParameters
end PitchProfile

public theorem rampSpec {S : ℝ} (hS : 100 ≤ S) :
    ∀ᶠ R in atTop, TransitionConditions S R := by
  filter_upwards [PitchProfile.plans hS] with R h
  intro r
  obtain ⟨P⟩ := h r.seam.bend r.pace
  exact Classical.epsilon_spec ⟨P.width, P.spec⟩

end Yamabe.Surgery.ToricCorner

end

end OAI
