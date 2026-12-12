module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Completion
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open OAI.NumberTheory.Transcendence.Schanuel.CAT Filter UniformSpace
open scoped NNReal Topology unitInterval

variable {X : Type*} [MetricSpace X] [Space X]

namespace Tangent

/-- The chord, clamped. -/
def radial (x y : X) (t : ℝ) : X := chord x y (Set.projIcc 0 1 zero_le_one t)

lemma radial_eq (x y : X) {t : ℝ} (ht : t ∈ I) :
    radial x y t = chord x y ⟨t, ht⟩ := by rw [radial, Set.projIcc_of_mem _ ht]

@[simp] lemma radial_zero (x y : X) : radial x y 0 = x := by simp [radial]
@[simp] lemma radial_one (x y : X) : radial x y 1 = y := by simp [radial]

theorem radial_left (x y : X) {t : ℝ} (ht : t ∈ I) :
    dist x (radial x y t) = t * dist x y := by
  rw [radial_eq _ _ ht, dist_comm, dist_chord_left]

theorem radial_right (x y : X) {t : ℝ} (ht : t ∈ I) :
    dist (radial x y t) y = (1-t) * dist x y := by
  rw [radial_eq _ _ ht, dist_chord_right]

theorem radial_mul (x y : X) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) :
    radial x (radial x y t) s = radial x y (s * t) := by
  rw [radial_eq _ _ hs, radial_eq _ _ ht, chord_chord_tip, mul_comm s t]
  exact (radial_eq x y ((⟨t, ht⟩ : I) * (⟨s, hs⟩ : I)).property).symm

theorem radial_contraction (o x y : X) {t : ℝ} (ht : t ∈ I) :
    dist (radial o x t) (radial o y t) ≤ t * dist x y := by
  rw [radial_eq _ _ ht, radial_eq _ _ ht]
  exact dist_chord_tip o x y ⟨t, ht⟩

theorem radial_cn (x y z : X) {t : ℝ} (ht : t ∈ I) :
    dist z (radial x y t) ^ 2 ≤
      (1-t) * dist z x ^ 2 + t * dist z y ^ 2 - (1-t) * t * dist x y ^ 2 := by
  rw [radial_eq _ _ ht]
  exact cn x y ⟨t, ht⟩ z

/-! ### Port: radial products and pseudometric (TangentRay) -/

/-- A comparison scalar product at two positive positions on radial segments.
Its supremum as the positions decrease is the tangent scalar product. -/
def radialPairing (o x y : X) (a b : ℝ) : ℝ :=
  (a ^ 2 * dist o x ^ 2 + b ^ 2 * dist o y ^ 2 -
    dist (radial o x a) (radial o y b) ^ 2) / (2 * a * b)

theorem radialPairing_comm (o x y : X) (a b : ℝ) :
    radialPairing o x y a b = radialPairing o y x b a := by
  unfold radialPairing
  rw [dist_comm (radial o x a) (radial o y b)]
  ring

theorem radialPairing_upper (o x y : X) {a b : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    radialPairing o x y a b ≤ dist o x * dist o y := by
  have hdx := dist_triangle o (radial o y b) (radial o x a)
  have hdy := dist_triangle o (radial o x a) (radial o y b)
  rw [radial_left o x ⟨ha.1.le, ha.2⟩, radial_left o y ⟨hb.1.le, hb.2⟩,
    dist_comm (radial o y b) (radial o x a)] at hdx
  rw [radial_left o x ⟨ha.1.le, ha.2⟩, radial_left o y ⟨hb.1.le, hb.2⟩] at hdy
  unfold radialPairing
  apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) ha.1) hb.1)).mpr
  have hs : (a * dist o x - b * dist o y) ^ 2 ≤
      dist (radial o x a) (radial o y b) ^ 2 := by
    have hp := mul_nonneg
      (show 0 ≤ dist (radial o x a) (radial o y b) -
        (a * dist o x - b * dist o y) by linarith)
      (show 0 ≤ dist (radial o x a) (radial o y b) +
        (a * dist o x - b * dist o y) by linarith)
    nlinarith
  nlinarith [hs]

/-- Comparison products increase when either point moves towards the base. -/
theorem radialPairing_antitone_left (o x y : X)
    {a a' b : ℝ} (ha : 0 < a) (haa : a ≤ a') (ha' : a' ≤ 1)
    (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    radialPairing o x y a' b ≤ radialPairing o x y a b := by
  have hap : 0 < a' := lt_of_lt_of_le ha haa
  have ht : a / a' ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(div_pos ha hap).le, (div_le_one hap).mpr haa⟩
  have hc := radial_cn o (radial o x a') (radial o y b) ht
  rw [radial_mul o x ht ⟨hap.le, ha'⟩, div_mul_cancel₀ a hap.ne',
    dist_comm (radial o y b) o, radial_left o y ⟨hb.1.le, hb.2⟩,
    radial_left o x ⟨hap.le, ha'⟩,
    dist_comm (radial o y b) (radial o x a),
    dist_comm (radial o y b) (radial o x a')] at hc
  unfold radialPairing
  apply (div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hap) hb.1)
    (mul_pos (mul_pos (by norm_num) ha) hb.1)).mpr
  have hc' := mul_le_mul_of_nonneg_left hc hap.le
  field_simp at hc'
  nlinarith [mul_nonneg hb.1.le (sub_nonneg.mpr hc')]

theorem radialPairing_antitone_right (o x y : X)
    {a b b' : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hb : 0 < b) (hbb : b ≤ b') (hb' : b' ≤ 1) :
    radialPairing o x y a b' ≤ radialPairing o x y a b := by
  rw [radialPairing_comm o x y a b', radialPairing_comm o x y a b]
  exact radialPairing_antitone_left o y x hb hbb hb' ha

/-- Definition by bounded supremum, so no completeness of the ambient CAT(0)
space is required to form comparison products in its tangent cone. -/
def tangentPairing (o x y : X) : ℝ :=
  sSup {v | ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ b ∈ Set.Ioc (0 : ℝ) 1,
    v = radialPairing o x y a b}

theorem tangentPairing_set_nonempty (o x y : X) :
    Set.Nonempty {v | ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ b ∈ Set.Ioc (0 : ℝ) 1,
      v = radialPairing o x y a b} :=
  ⟨_, 1, by norm_num, 1, by norm_num, rfl⟩

theorem tangentPairing_set_bddAbove (o x y : X) :
    BddAbove {v | ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ b ∈ Set.Ioc (0 : ℝ) 1,
      v = radialPairing o x y a b} := by
  refine ⟨dist o x * dist o y, ?_⟩
  rintro v ⟨a, ha, b, hb, rfl⟩
  exact radialPairing_upper o x y ha hb

theorem radialPairing_le_tangentPairing (o x y : X) {a b : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    radialPairing o x y a b ≤ tangentPairing o x y :=
  le_csSup (tangentPairing_set_bddAbove o x y) ⟨a, ha, b, hb, rfl⟩

theorem tangentPairing_upper (o x y : X) :
    tangentPairing o x y ≤ dist o x * dist o y := by
  apply csSup_le (tangentPairing_set_nonempty o x y)
  rintro v ⟨a, ha, b, hb, rfl⟩
  exact radialPairing_upper o x y ha hb

theorem tangentPairing_comm (o x y : X) :
    tangentPairing o x y = tangentPairing o y x := by
  unfold tangentPairing
  congr 1
  ext v
  constructor <;> rintro ⟨a, ha, b, hb, rfl⟩
  · exact ⟨b, hb, a, ha, radialPairing_comm o x y a b⟩
  · exact ⟨b, hb, a, ha, radialPairing_comm o y x a b⟩

theorem tangentPairing_self (o x : X) :
    tangentPairing o x x = dist o x ^ 2 := by
  apply le_antisymm
  · simpa only [pow_two] using tangentPairing_upper o x x
  · have hl := radialPairing_le_tangentPairing o x x (a := 1) (b := 1)
      (by norm_num) (by norm_num)
    simpa [radialPairing] using hl

theorem radialPairing_tendsto (o x y : X)
    {ι : Type*} {F : Filter ι} {a b : ι → ℝ}
    (ha : Tendsto a F (𝓝 0)) (hb : Tendsto b F (𝓝 0))
    (hap : ∀ᶠ i in F, 0 < a i) (hbp : ∀ᶠ i in F, 0 < b i) :
    Tendsto (fun i => radialPairing o x y (a i) (b i)) F
      (𝓝 (tangentPairing o x y)) := by
  apply tendsto_order.mpr
  constructor
  · intro v hv
    obtain ⟨w, ⟨a', ha', b', hb', rfl⟩, hvw⟩ :=
      exists_lt_of_lt_csSup (tangentPairing_set_nonempty o x y) hv
    filter_upwards [hap, hbp, ha.eventually (gt_mem_nhds ha'.1),
      hb.eventually (gt_mem_nhds hb'.1)] with i hai hbi hai' hbi'
    exact hvw.trans_le ((radialPairing_antitone_left o x y hai hai'.le ha'.2 hb').trans
      (radialPairing_antitone_right o x y ⟨hai, hai'.le.trans ha'.2⟩
        hbi hbi'.le hb'.2))
  · intro v hv
    filter_upwards [hap, hbp, ha.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hb.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with i hai hbi hai' hbi'
    exact (radialPairing_le_tangentPairing o x y ⟨hai, hai'.le⟩ ⟨hbi, hbi'.le⟩).trans_lt hv

/-- Distance between formal nonnegative multiples of two radial directions. -/
def tangentDist (o x y : X) (r s : ℝ) : ℝ :=
  Real.sqrt (r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
    2 * r * s * tangentPairing o x y)

theorem tangentDist_sq_nonneg (o x y : X) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
      2 * r * s * tangentPairing o x y := by
  have hh := tangentPairing_upper o x y
  nlinarith [mul_nonneg (mul_nonneg hr hs) (sub_nonneg.mpr hh),
    sq_nonneg (r * dist o x - s * dist o y)]

theorem tangentDist_sq (o x y : X) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    tangentDist o x y r s ^ 2 = r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
      2 * r * s * tangentPairing o x y :=
  Real.sq_sqrt (tangentDist_sq_nonneg o x y hr hs)

theorem tangentDist_comm (o x y : X) (r s : ℝ) :
    tangentDist o x y r s = tangentDist o y x s r := by
  unfold tangentDist
  rw [tangentPairing_comm o x y]
  congr 1
  ring

@[simp] theorem tangentDist_zero_left (o x y : X) {s : ℝ}
    (hs : 0 ≤ s) : tangentDist o x y 0 s = s * dist o y := by
  unfold tangentDist
  have he : (0 : ℝ) ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
      2 * 0 * s * tangentPairing o x y = (s * dist o y) ^ 2 := by ring
  rw [he, Real.sqrt_sq (mul_nonneg hs dist_nonneg)]

@[simp] theorem tangentDist_zero_right (o x y : X) {r : ℝ}
    (hr : 0 ≤ r) : tangentDist o x y r 0 = r * dist o x := by
  rw [tangentDist_comm, tangentDist_zero_left o y x hr]

theorem tangentDist_tendsto_pos (o x y : X) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    Tendsto (fun t : ℝ => dist (radial o x (t * r)) (radial o y (t * s)) / t)
      (𝓝[>] 0) (𝓝 (tangentDist o x y r s)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have htr : Tendsto (fun t : ℝ => t * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const r
  have hts : Tendsto (fun t : ℝ => t * s) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const s
  have hp := radialPairing_tendsto o x y htr hts
    (htp.mono fun _ hx => mul_pos hx hr) (htp.mono fun _ hx => mul_pos hx hs)
  have hl : Tendsto (fun t : ℝ => Real.sqrt
      (r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
        2 * r * s * radialPairing o x y (t * r) (t * s))) (𝓝[>] 0)
      (𝓝 (tangentDist o x y r s)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul hp)).sqrt
  apply hl.congr'
  filter_upwards [htp] with t htp'
  unfold radialPairing
  have he : r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
      2 * r * s * (( (t * r) ^ 2 * dist o x ^ 2 + (t * s) ^ 2 * dist o y ^ 2 -
        dist (radial o x (t * r)) (radial o y (t * s)) ^ 2) /
          (2 * (t * r) * (t * s))) =
      (dist (radial o x (t * r)) (radial o y (t * s)) / t) ^ 2 := by
    field_simp
    ring
  rw [he, Real.sqrt_sq (div_nonneg dist_nonneg htp'.le)]

theorem tangentDist_tendsto_zero_left (o x y : X) {s : ℝ}
    (hs : 0 ≤ s) :
    Tendsto (fun t : ℝ => dist (radial o x (t * 0)) (radial o y (t * s)) / t)
      (𝓝[>] 0) (𝓝 (tangentDist o x y 0 s)) := by
  rw [tangentDist_zero_left o x y hs]
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have hts : Tendsto (fun t : ℝ => t * s) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const s
  apply tendsto_const_nhds.congr'
  filter_upwards [htp, hts.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with t htp' hts'
  rw [mul_zero, radial_zero,
    radial_left o y ⟨mul_nonneg htp'.le hs, hts'⟩]
  field_simp

theorem tangentDist_tendsto (o x y : X) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Tendsto (fun t : ℝ => dist (radial o x (t * r)) (radial o y (t * s)) / t)
      (𝓝[>] 0) (𝓝 (tangentDist o x y r s)) := by
  rcases eq_or_lt_of_le hr with he | hr
  · subst r
    exact tangentDist_tendsto_zero_left o x y hs
  rcases eq_or_lt_of_le hs with he | hs
  · subst s
    simpa only [dist_comm, tangentDist_comm o x y r 0] using
      tangentDist_tendsto_zero_left o y x hr.le
  exact tangentDist_tendsto_pos o x y hr hs

theorem tangentDist_triangle (o x y z : X) {r s t : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    tangentDist o x z r t ≤ tangentDist o x y r s + tangentDist o y z s t := by
  apply le_of_tendsto_of_tendsto (tangentDist_tendsto o x z hr ht)
    ((tangentDist_tendsto o x y hr hs).add (tangentDist_tendsto o y z hs ht))
  filter_upwards [show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from eventually_mem_nhdsWithin]
    with a ha
  simpa only [add_div] using div_le_div_of_nonneg_right
    (dist_triangle (radial o x (a * r)) (radial o y (a * s))
      (radial o z (a * t))) ha.le

theorem tangentDist_same (o x : X) (r s : ℝ) :
    tangentDist o x x r s = |r - s| * dist o x := by
  unfold tangentDist
  rw [tangentPairing_self]
  have he : r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o x ^ 2 -
      2 * r * s * dist o x ^ 2 = ((r - s) * dist o x) ^ 2 := by ring
  rw [he, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg dist_nonneg]

theorem tangentDist_radial_left (o x y : X) {a r s : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    tangentDist o (radial o x a) y r s = tangentDist o x y (r * a) s := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have htr : Tendsto (fun t : ℝ => t * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const r
  have he : (fun t : ℝ =>
      dist (radial o (radial o x a) (t * r)) (radial o y (t * s)) / t)
      =ᶠ[𝓝[>] 0] (fun t : ℝ =>
      dist (radial o x (t * (r * a))) (radial o y (t * s)) / t) := by
    filter_upwards [htp, htr.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with t ht' htr'
    rw [radial_mul o x ⟨mul_nonneg ht'.le hr, htr'⟩ ha, mul_assoc]
  exact tendsto_nhds_unique ((tangentDist_tendsto o (radial o x a) y hr hs).congr' he)
    (tangentDist_tendsto o x y (mul_nonneg hr ha.1) hs)

/-- Metric form of the log comparison, for any common radial factor. -/
theorem tangentDist_le (o x y : X) {r : ℝ} (hr : 0 ≤ r) :
    tangentDist o x y r r ≤ r * dist x y := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have htr : Tendsto (fun t : ℝ => t * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const r
  apply le_of_tendsto_of_tendsto (tangentDist_tendsto o x y hr hr) tendsto_const_nhds
  filter_upwards [htp, htr.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with t ht' htr'
  apply (div_le_iff₀ ht').mpr
  calc
    dist (radial o x (t * r)) (radial o y (t * r)) ≤ (t * r) * dist x y :=
      radial_contraction o x y ⟨mul_nonneg ht'.le hr, htr'⟩
    _ = (r * dist x y) * t := by ring

/-! ### Port: endpoint limit (CATZeroFurther) -/

/-- The elementary endpoint estimate behind first variation: fixing one
radial endpoint changes a comparison product by O(a/b).
It follows from the triangle inequality and convexity of the real square. -/
theorem radialPairing_endpoint_gap (o x y : X) {a b : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    2 * b * (radialPairing o x y a b - radialPairing o x y a 1) ≤
      a * dist o x ^ 2 := by
  let u := dist (radial o x a) (radial o y b)
  let v := dist (radial o x a) y
  have htri : v ≤ u + (1 - b) * dist o y := by
    have he := dist_triangle (radial o x a) (radial o y b) y
    rw [radial_right o y ⟨hb.1.le, hb.2⟩] at he
    exact he
  have huv : v ^ 2 ≤ (u + (1 - b) * dist o y) ^ 2 := by
    have hv : 0 ≤ v := dist_nonneg
    have hu : 0 ≤ u := dist_nonneg
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (dist_nonneg (x := o) (y := y))]
  have hs : b * v ^ 2 ≤ u ^ 2 + b * (1 - b) * dist o y ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left huv hb.1.le,
      mul_nonneg (sub_nonneg.mpr hb.2) (sq_nonneg (u - b * dist o y))]
  have he₁ : 2 * a * radialPairing o x y a 1 =
      a ^ 2 * dist o x ^ 2 + dist o y ^ 2 - v ^ 2 := by
    dsimp [radialPairing, v]
    rw [radial_one]
    field_simp [ha.1.ne', hb.1.ne']
  have he₂ : 2 * a * b * radialPairing o x y a b =
      a ^ 2 * dist o x ^ 2 + b ^ 2 * dist o y ^ 2 - u ^ 2 := by
    dsimp [radialPairing, u]
    field_simp [ha.1.ne', hb.1.ne']
  apply (mul_le_mul_iff_of_pos_left ha.1).mp
  have he₁' := congrArg (fun z : ℝ => b * z) he₁
  nlinarith [mul_nonneg hb.1.le (mul_nonneg (sq_nonneg a) (sq_nonneg (dist o x)))]

theorem radialPairing_endpoint_tendsto (o x y : X) :
    Tendsto (fun t : ℝ => radialPairing o x y (t ^ 2) 1) (𝓝[>] 0)
      (𝓝 (tangentPairing o x y)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have hlim := radialPairing_tendsto o x y (a := fun t => t ^ 2) (by simpa using ht.pow 2) ht
    (htp.mono fun _ hh => sq_pos_of_pos hh) htp
  have hlo : Tendsto (fun t : ℝ => radialPairing o x y (t ^ 2) t -
      t * dist o x ^ 2 / 2) (𝓝[>] 0) (𝓝 (tangentPairing o x y)) := by
    simpa using hlim.sub ((ht.mul_const (dist o x ^ 2)).div_const 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [htp, ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with t ht0 ht1
    have hts : t ^ 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨sq_pos_of_pos ht0, by nlinarith⟩
    have he := radialPairing_endpoint_gap o x y hts ⟨ht0, ht1⟩
    apply (mul_le_mul_iff_of_pos_left ht0).mp
    nlinarith
  · filter_upwards [htp, ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with t ht0 ht1
    exact radialPairing_le_tangentPairing o x y ⟨sq_pos_of_pos ht0, by nlinarith⟩
      (by norm_num)

end Tangent

/-! ### Port: completion (TangentRay, TangentCone) -/

/-- Represented directions with an arbitrary nonnegative radial length factor.
Zero-distance representatives are identified by the Hausdorff completion. -/
structure TangentRay (o : X) where
  weight : ℝ≥0
  point : X

namespace TangentRay
variable (o : X)

instance : PseudoMetricSpace (TangentRay o) where
  dist p q := Tangent.tangentDist o p.point q.point p.weight q.weight
  dist_self p := by rw [Tangent.tangentDist_same]; simp
  dist_comm p q := Tangent.tangentDist_comm o p.point q.point p.weight q.weight
  dist_triangle p q r := Tangent.tangentDist_triangle o p.point q.point r.point
    p.weight.coe_nonneg q.weight.coe_nonneg r.weight.coe_nonneg

def vertex : TangentRay o := ⟨0, o⟩
def log (x : X) : TangentRay o := ⟨1, x⟩
def scale (r : ℝ≥0) (p : TangentRay o) : TangentRay o := ⟨r * p.weight, p.point⟩

theorem dist_def (p q : TangentRay o) :
    dist p q = Tangent.tangentDist o p.point q.point p.weight q.weight := rfl

theorem dist_sq (p q : TangentRay o) :
    dist p q ^ 2 = (p.weight : ℝ) ^ 2 * dist o p.point ^ 2 +
      (q.weight : ℝ) ^ 2 * dist o q.point ^ 2 -
        2 * (p.weight : ℝ) * (q.weight : ℝ) * Tangent.tangentPairing o p.point q.point :=
  Tangent.tangentDist_sq o p.point q.point p.weight.coe_nonneg q.weight.coe_nonneg

theorem dist_vertex (p : TangentRay o) :
    dist (vertex o) p = (p.weight : ℝ) * dist o p.point :=
  Tangent.tangentDist_zero_left o o p.point p.weight.coe_nonneg

theorem radial_metric (r s : ℝ≥0) (p q : TangentRay o) :
    dist (scale o r p) (scale o s q) ^ 2 =
      ((r : ℝ) ^ 2 - (r : ℝ) * (s : ℝ)) * dist (vertex o) p ^ 2 +
      ((s : ℝ) ^ 2 - (r : ℝ) * (s : ℝ)) * dist (vertex o) q ^ 2 +
      (r : ℝ) * (s : ℝ) * dist p q ^ 2 := by
  rw [dist_sq, dist_vertex, dist_vertex, dist_sq]
  dsimp only [scale, NNReal.coe_mul]
  ring

theorem dist_scale (r : ℝ≥0) (p q : TangentRay o) :
    dist (scale o r p) (scale o r q) = (r : ℝ) * dist p q := by
  have he := radial_metric o r r p q
  have hn := dist_nonneg (x := scale o r p) (y := scale o r q)
  have hn' := mul_nonneg r.coe_nonneg (dist_nonneg (x := p) (y := q))
  nlinarith

theorem scale_lipschitz (r : ℝ≥0) : LipschitzWith r (scale o r) :=
  LipschitzWith.of_dist_le_mul fun p q => (dist_scale o r p q).le

end TangentRay

/-- The completed cone of represented directions, built from radial CAT(0)
comparison limits rather than postulated to exist. -/
abbrev Tangent (o : X) := Completion (TangentRay o)

namespace Tangent
variable (o : X)

def vertex : Tangent o := (TangentRay.vertex o : TangentRay o)
def log (x : X) : Tangent o := (TangentRay.log o x : TangentRay o)
def scaleN (r : ℝ≥0) : Tangent o → Tangent o :=
  Completion.map (TangentRay.scale o r)

theorem scaleN_coe (r : ℝ≥0) (p : TangentRay o) :
    scaleN o r p = (TangentRay.scale o r p : TangentRay o) :=
  Completion.map_coe (TangentRay.scale_lipschitz o r).uniformContinuous p

@[fun_prop] theorem continuous_scaleN (r : ℝ≥0) : Continuous (scaleN o r) := Completion.continuous_map

theorem scaleN_zero (x : Tangent o) : scaleN o 0 x = vertex o := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_scaleN o 0) continuous_const
  | ih p =>
    rw [scaleN_coe]
    apply dist_eq_zero.mp
    rw [vertex, Completion.dist_eq, dist_comm, TangentRay.dist_vertex]
    simp [TangentRay.scale]

theorem scaleN_one (x : Tangent o) : scaleN o 1 x = x := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_scaleN o 1) continuous_id
  | ih p =>
    rw [scaleN_coe]
    congr 1
    cases p
    simp [TangentRay.scale]

theorem radial_metric (r s : ℝ≥0) (x y : Tangent o) :
    dist (scaleN o r x) (scaleN o s y) ^ 2 =
      ((r : ℝ) ^ 2 - (r : ℝ) * (s : ℝ)) * dist (vertex o) x ^ 2 +
      ((s : ℝ) ^ 2 - (r : ℝ) * (s : ℝ)) * dist (vertex o) y ^ 2 +
      (r : ℝ) * (s : ℝ) * dist x y ^ 2 := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
    apply isClosed_eq <;> fun_prop
  | ih p q =>
    rw [scaleN_coe, scaleN_coe]
    simpa only [vertex, Completion.dist_eq] using TangentRay.radial_metric o r s p q

theorem dist_log_le (x y : X) : dist (log o x) (log o y) ≤ dist x y := by
  rw [log, log, Completion.dist_eq]
  change Tangent.tangentDist o x y 1 1 ≤ dist x y
  simpa only [one_mul] using Tangent.tangentDist_le o x y (r := 1) (by norm_num)

theorem log_lipschitz : LipschitzWith 1 (log o) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one, one_mul] using dist_log_le o x y

theorem dist_vertex_log (x : X) : dist (vertex o) (log o x) = dist o x := by
  rw [vertex, log, Completion.dist_eq, TangentRay.dist_vertex]
  simp only [TangentRay.log, NNReal.coe_one, one_mul]

instance : Zero (TangentRay o) := ⟨TangentRay.vertex o⟩

lemma vertex_eq_zero : vertex o = 0 := rfl

variable {o}

/-! ### API (also adapts elementary pairing laws as in OAI CATZero) -/

def scale (r : ℝ) (v : Tangent o) : Tangent o := scaleN o r.toNNReal v
def size (v : Tangent o) : ℝ := dist 0 v
def pair (v w : Tangent o) : ℝ := (size v ^ 2 + size w ^ 2 - dist v w ^ 2) / 2

variable (v w : Tangent o)

@[simp] lemma size_zero : size (0 : Tangent o) = 0 := by simp [size]

lemma size_nonneg : 0 ≤ size v := dist_nonneg

lemma size_eq_zero : size v = 0 ↔ v = 0 := by rw [size, dist_comm, dist_eq_zero]

@[simp] lemma size_log (o x : X) : size (log o x) = dist o x := dist_vertex_log o x

@[simp] lemma log_self (o : X) : log o o = 0 := by rw [← size_eq_zero, size_log, dist_self]

lemma pair_comm : pair v w = pair w v := by
  unfold pair
  rw [dist_comm, add_comm]

@[simp] lemma pair_self : pair v v = size v ^ 2 := by
  rw [pair, dist_self]
  ring

@[simp] lemma pair_zero_left : pair 0 v = 0 := by simp [pair, size]
@[simp] lemma pair_zero_right : pair v 0 = 0 := by rw [pair_comm, pair_zero_left]

lemma pair_log (o x y : X) :
    pair (log o x) (log o y) = tangentPairing o x y := by
  rw [pair, size_log, size_log, log, log, Completion.dist_eq, TangentRay.dist_sq]
  dsimp only [TangentRay.log, NNReal.coe_one]
  ring

lemma dist_sq :
    dist v w ^ 2 = size v ^ 2 + size w ^ 2 - 2 * pair v w := by
  rw [pair]
  ring

@[simp] lemma scale_one : scale 1 v = v := by
  rw [scale, Real.toNNReal_one, scaleN_one]

@[simp] lemma scale_zero : scale 0 v = 0 := by
  rw [scale, Real.toNNReal_zero, scaleN_zero, vertex_eq_zero]

variable {r s : ℝ}

lemma dist_sq_scale (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (scale r v) (scale s w) ^ 2 =
      (r * size v) ^ 2 + (s * size w) ^ 2 - 2 * r * s * pair v w := by
  rw [scale, scale, radial_metric, Real.coe_toNNReal _ hr, Real.coe_toNNReal _ hs,
    vertex_eq_zero, pair, size, size]
  ring

lemma size_scale (hr : 0 ≤ r) :
    size (scale r v) = r * size v := by
  rw [← sq_eq_sq₀ (size_nonneg _) (mul_nonneg hr (size_nonneg _)), size, ← scale_zero v]
  rw [dist_sq_scale _ _ le_rfl hr]
  ring

lemma pair_scale_left (hr : 0 ≤ r) :
    pair (scale r v) w = r * pair v w := by
  have h := dist_sq_scale v w hr zero_le_one
  rw [scale_one] at h
  rw [pair, size_scale _ hr, h]
  ring

lemma pair_scale_right (hr : 0 ≤ r) :
    pair v (scale r w) = r * pair v w := by
  rw [pair_comm, pair_scale_left _ _ hr, pair_comm]

lemma dist_scale (hr : 0 ≤ r) :
    dist (scale r v) (scale r w) = r * dist v w := by
  rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg hr dist_nonneg), dist_sq_scale _ _ hr hr,
      mul_pow r (dist v w), dist_sq]
  ring

lemma scale_scale (hr : 0 ≤ r) (hs : 0 ≤ s) :
    scale r (scale s v) = scale (r*s) v := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, dist_sq_scale _ _ hr (mul_nonneg hr hs),
      size_scale _ hs, pair_scale_left _ _ hs, pair_self]
  ring

lemma dist_scale_scale (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (scale r v) (scale s v) = |r-s| * size v := by
  rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) (size_nonneg _)),
      mul_pow, sq_abs, dist_sq_scale _ _ hr hs, pair_self]
  ring

lemma scale_max_zero (r : ℝ) : scale (max r 0) v = scale r v := by
  have h : (max r 0).toNNReal = r.toNNReal := by ext; simp [Real.coe_toNNReal']
  rw [scale, h, scale]

@[simp] lemma scale_origin (r : ℝ) : scale r (0 : Tangent o) = 0 := by
  rw [← scale_max_zero, ← size_eq_zero, size_scale _ (le_max_right _ _), size_zero, mul_zero]

@[fun_prop] lemma continuous_log (o : X) : Continuous (log o) :=
  (log_lipschitz o).continuous

@[fun_prop] lemma continuous_size : Continuous (size : Tangent o → ℝ) :=
  continuous_const.dist continuous_id

@[fun_prop] lemma continuous_pair {A : Type*} [TopologicalSpace A] {f g : A → Tangent o}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => pair (f x) (g x)) := by
  unfold pair
  fun_prop

lemma tendsto_scale {A : Type*} {f : A → ℝ} {g : A → Tangent o} {v : Tangent o} {l : Filter A}
    (hf : Tendsto f l (𝓝 r)) (hg : Tendsto g l (𝓝 v)) :
    Tendsto (fun x => scale (f x) (g x)) l (𝓝 (scale r v)) := by
  let h := hf.max (tendsto_const_nhds (x := (0:ℝ)))
  have H := (h.mul (hg.dist tendsto_const_nhds (b := v))).add
    ((h.sub_const (max r 0)).abs.mul_const (size v))
  simp only [dist_self, mul_zero, sub_self, abs_zero, zero_mul, add_zero] at H
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun x => ?_) H
  rw [← scale_max_zero, ← scale_max_zero v]
  exact (dist_triangle _ (scale (max (f x) 0) v) _).trans_eq (by
    rw [dist_scale _ _ (le_max_right _ _), dist_scale_scale _ (le_max_right _ _) (le_max_right _ _)])

@[fun_prop] lemma continuous_scale {A : Type*} [TopologicalSpace A] {f : A → ℝ} {g : A → Tangent o}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => scale (f x) (g x)) :=
  continuous_iff_continuousAt.2 fun _ => tendsto_scale hf.continuousAt hg.continuousAt

lemma sub_pair_le (u : Tangent o) : pair u v - pair u w ≤ size u * dist v w := by
  -- Compare (tiny scaled w)'s distance to u via (tiny scaled v).
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h1 := (tendsto_const_nhds (x := u)).dist (tendsto_scale h0 (tendsto_const_nhds (x := v)))
  rw [scale_zero, dist_comm u] at h1
  have h2 := (h1.mul_const (dist v w)).add (h0.mul_const
    ((size v^2 - size w^2 + dist v w^2)/2))
  rw [zero_mul, add_zero] at h2
  apply ge_of_tendsto h2
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
  have hd := pow_le_pow_left₀ dist_nonneg (dist_triangle u (scale t v) (scale t w)) 2
  rw [dist_scale _ _ ht.le, add_sq, dist_sq u (scale t w), size_scale _ ht.le,
      pair_scale_right _ _ ht.le, dist_sq u (scale t v), size_scale _ ht.le,
      pair_scale_right _ _ ht.le] at hd
  linear_combination hd

lemma abs_sub_pair_le (u : Tangent o) : |pair u v - pair u w| ≤ size u * dist v w :=
  abs_sub_le_iff.2 ⟨sub_pair_le _ _ _, by rw [dist_comm]; exact sub_pair_le _ _ _⟩

lemma abs_pair_le : |pair v w| ≤ size v * size w := by
  simpa [size, dist_comm w] using abs_sub_pair_le w 0 v

/-! ### Represented rays -/

lemma scale_log (o x : X) (r : ℝ) :
    scale r (log o x) = (⟨r.toNNReal, x⟩ : TangentRay o) := by
  rw [scale, log, scaleN_coe]
  simp only [TangentRay.scale, TangentRay.log, mul_one]

lemma scale_log_coe (o x : X) (r : ℝ≥0) :
    scale r (log o x) = (⟨r, x⟩ : TangentRay o) := by
  rw [scale_log, Real.toNNReal_coe]

lemma log_chord (o x : X) (s : I) :
    log o (chord o x s) = scale s (log o x) := by
  rw [scale_log, log, ← dist_eq_zero, Completion.dist_eq, TangentRay.dist_def]
  change tangentDist o (chord o x s) x 1 s.val.toNNReal = 0
  rw [Real.coe_toNNReal _ s.2.1, ← radial_eq o x s.2,
      tangentDist_radial_left o x x s.2 zero_le_one s.2.1, one_mul, tangentDist_same]
  simp

lemma induction {p : Tangent o → Prop}
    (hp : IsClosed {v | p v}) (hl : ∀ x (r : ℝ), 0 ≤ r → p (scale r (log o x))) :
    p v := by
  induction v using Completion.induction_on with
  | hp => exact hp
  | ih y =>
    obtain ⟨r, x⟩ := y
    rw [← scale_log_coe]
    exact hl _ _ r.coe_nonneg

/-- This checkable API identifies the completed-cone model including
scale on the completion.

* The metric is complete.
* Nonnegative multiples of logs are dense.
* Single-position size and two-position pairings of logs are prescribed;
  `tangentPairing` is the sup over positive positions and we include
  the limit below to see the angle interpretation.
* Scaling respects the cone action law, size and pairing (and thus
  is continuous in the vector; hence determined by values on scaled logs).
-/
theorem model (o : X) :
    CompleteSpace (Tangent o) ∧
    (∀ (x : X) (t : ℝ), t ∈ I →
      dist o (radial o x t) = t * dist o x ∧ dist (radial o x t) x = (1-t) * dist o x) ∧
    Dense {u : Tangent o | ∃ (x : X) (r : ℝ), 0 ≤ r ∧ u = scale r (log o x)} ∧
    (∀ x, size (log o x) = dist o x) ∧
    (∀ x y, Tendsto (fun p : ℝ × ℝ => radialPairing o x y p.1 p.2)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 (pair (log o x) (log o y)))) ∧
    (∀ v : Tangent o, scale 1 v = v) ∧
    (∀ (v : Tangent o) (r s : ℝ), 0 ≤ r → 0 ≤ s →
      scale r (scale s v) = scale (r*s) v) ∧
    (∀ (v : Tangent o) (r : ℝ), 0 ≤ r → size (scale r v) = r * size v) ∧
    (∀ (v w : Tangent o) (r : ℝ), 0 ≤ r → pair (scale r v) w = r * pair v w) := by
  refine ⟨inferInstance, (fun x _ h => ⟨radial_left o x h, radial_right _ _ h⟩),
    fun v => ?_, size_log o, fun x y => ?_, scale_one,
    fun v _ _ => scale_scale v, fun v _ => size_scale v,
    fun v w _ => pair_scale_left v w⟩
  · refine induction v isClosed_closure (fun x r hr => subset_closure ?_)
    exact ⟨x, r, hr, rfl⟩
  · rw [pair_log]
    exact radialPairing_tendsto _ _ _
      (tendsto_fst.mono_right nhdsWithin_le_nhds)
      (tendsto_snd.mono_right nhdsWithin_le_nhds)
      (tendsto_fst.eventually eventually_mem_nhdsWithin)
      (tendsto_snd.eventually eventually_mem_nhdsWithin)

/-! ### First variation -/

lemma first_unit (o x y : X) :
    Tendsto (fun t : ℝ => (dist (radial o x t) y ^ 2 - dist o y ^ 2) / (2*t))
      (𝓝[>] 0) (𝓝 (-pair (log o x) (log o y))) := by
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using h0.sqrt, ?_⟩
    exact eventually_mem_nhdsWithin.mono fun _ h => Real.sqrt_pos.2 h
  rw [pair_log]
  have h := ((radialPairing_endpoint_tendsto o x y).comp hs).neg.add
    (h0.mul_const (dist o x ^ 2 / 2))
  rw [zero_mul, add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [Function.comp_apply, Real.sq_sqrt ht.le, radialPairing, radial_one]
  field_simp
  ring

lemma first (o x y : X) (hr : 0 ≤ r) :
    Tendsto (fun t : ℝ => (dist (radial o x (t*r)) y ^ 2 - dist o y ^ 2) / (2*t))
      (𝓝[>] 0) (𝓝 (-pair (scale r (log o x)) (log o y))) := by
  rcases hr.eq_or_lt with rfl|hr
  · simp
  rw [pair_scale_left _ _ hr.le, ← mul_neg]
  have h : Tendsto (fun t : ℝ => t*r) (𝓝[>] 0) (𝓝[>] 0) := by
    have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using h0.mul_const r, ?_⟩
    exact eventually_mem_nhdsWithin.mono fun _ ht => mul_pos ht hr
  refine (((first_unit o x y).comp h).const_mul r).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [Function.comp_apply]
  field_simp

end Tangent
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
