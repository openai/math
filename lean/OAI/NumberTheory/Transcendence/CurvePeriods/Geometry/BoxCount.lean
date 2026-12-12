module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Polygon

/-! # Boxes from convergence

Adelic counts, containment, spanning, and box minima under the hypothesis
of convergence of the system. We apply Arith bounds to the boxes,
using shifted systems to allow for row perturbations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d : Type}

open Gauge

variable [Fintype d]

namespace TestSystem

variable (A : TestSystem S d)

def shift (e : ℝ) : TestSystem S d :=
  A.perturb (fun _ _ => e)

omit [Fintype d] in
lemma mag_shift (e t : ℝ) :
    (A.shift e).mag t = fun v x =>
      exp (S.fill (fun _ => -(e*t)) v) * A.mag t v x := by
  ext v x
  by_cases hv : v ∈ S
  · rw [mag_eq_test _ _ hv, A.mag_eq_test _ hv, Marks.fill, dite_eq_left hv,
      Tests.mag_iSup, Tests.mag_iSup, Real.mul_iSup_of_nonneg (exp_pos _).le]
    refine iSup_congr fun i => ?_
    rw [← mul_assoc, ← exp_add, neg_add_eq_sub, ← sub_mul]
    rfl
  · rw [mag_unmarked _ _ hv, A.mag_unmarked _ hv, S.fill_zero _ hv, exp_zero, one_mul]

lemma ht_shift (e t : ℝ) {x} (hx : x ≠ 0) :
    (A.shift e).ht t x = A.ht t x - S.mass * e * t := by
  change height ((A.shift e).mag t) _ = height (A.mag t) _ - _
  rw [mag_shift, (A.good t).height_scale (S.light_fill _) hx, S.mean_fill_const,
    mul_neg, ← mul_assoc, sub_eq_add_neg]

omit [Fintype d] in
lemma box_exp (t s e : ℝ) :
    A.box (exp t) s e = ball ((A.shift e).mag t) (s * t) := by
  ext x
  rw [box, Set.mem_ofPred, log_exp, mag_shift, mem_ball]
  refine forall_congr' fun v => ?_
  by_cases hv : v ∈ S
  · rw [Marks.fill, dite_eq_left hv, exp_neg, inv_mul_le_iff₀ (exp_pos _), ← exp_add]
    by_cases ha : v.IsInf
    · rw [ite_eq_left ha, arch_eq (show IsArch v from ha), ← exp_mul, ← add_mul]
      ring_nf
    · rw [ite_eq_right ha, ite_eq_left hv, arch_eq_zero (show ¬ IsArch v from ha), add_zero, ← exp_mul,
        mul_comm t e]
  · have ha : ¬ v.IsInf := fun h => hv (S.mem_of_isInf h)
    rw [ite_eq_right ha, ite_eq_right hv, S.fill_zero _ hv, exp_zero, one_mul,
      arch_eq_zero (show ¬ IsArch v from ha), exp_zero]

lemma box_exp_nonempty (t s e : ℝ) : (A.box (exp t) s e).Nonempty := by
  rw [box_exp]
  refine ⟨0,fun v => ?_⟩
  rw [mag_zero]
  exact (exp_pos _).le
variable [MinkowskiLaws.{0,0}]

lemma minimum_shift (e t : ℝ) {i} (hi : i < Fintype.card d) :
    (A.shift e).minimum t i = A.minimum t i - S.mass * e * t := by
  apply le_antisymm
  · rw [sub_eq_add_neg]
    exact minimum_le_add (fun x hx => (ht_shift A e t hx).le) hi
  · rw [sub_le_iff_le_add]
    exact minimum_le_add (fun x hx => by rw [ht_shift A e t hx, sub_add_cancel]) hi

lemma box_exp_finite (t s e : ℝ) : (A.box (exp t) s e).Finite := by
  rw [box_exp]
  exact MinkowskiLaws.finite ((A.shift e).good t) _

lemma box_upper (t s e : ℝ) :
    Submodule.span K (A.box (exp t) s e) ≤ A.low t ((s + S.mass * e) * t) := by
  rw [box_exp, Submodule.span_le]
  intro x hx
  by_cases hx0 : x = 0
  · subst x; exact Submodule.zero_mem _
  have hle : (A.shift e).ht t x ≤ s * t :=
    MinkowskiLaws.height_le ((A.shift e).good t) hx hx0
  rw [ht_shift A e t hx0, sub_le_iff_le_add, ← add_mul] at hle
  exact mem_low hle

lemma box_lower : ∃ C : ℝ, ∀ t s e,
    A.low t ((s + S.mass * e) * t - C) ≤ Submodule.span K (A.box (exp t) s e) := by
  obtain ⟨C,hC⟩ := uniform_representative S d
  refine ⟨C,fun t s e => low_le fun x hx hle => ?_⟩
  obtain ⟨c,hc,hm⟩ := hC (A.shift e) t x
  rw [box_exp]
  rw [add_mul] at hle
  have hle' : (A.shift e).ht t x + C ≤ s * t := by
    rw [ht_shift A e t hx]
    linarith
  refine (Submodule.smul_mem_iff _ hc).mp (Submodule.subset_span ?_)
  exact fun v => (hm v).trans (exp_le_exp.mpr (arch_mono v hle'))

lemma eventually_box_upper {s b δ : ℝ} (h : s + S.mass * δ ≤ b) :
    ∀ᶠ t in atTop, Submodule.span K (A.box (exp t) s δ) ≤ A.low t (b * t) :=
  (eventually_ge_atTop (0:ℝ)).mono fun t ht =>
    (A.box_upper t s δ).trans (A.low_mono t (mul_le_mul_of_nonneg_right h ht))

lemma eventually_box_lower {a s δ : ℝ} (h : a + S.mass * δ < s) :
    ∀ᶠ t in atTop, A.low t (a * t) ≤ Submodule.span K (A.box (exp t) s (-δ)) := by
  obtain ⟨C,hC⟩ := A.box_lower
  rw [← lt_sub_iff_add_lt, sub_eq_add_neg, ← mul_neg] at h
  exact (eventually_add_lt_slope h C).mono fun t ht =>
    (A.low_mono t (le_sub_iff_add_le.mpr ht.le)).trans (hC t s _)

/-! ## Counts -/

lemma log_box_estimate :
    ∃ C : ℝ, ∀ t s e,
      |log (A.box (exp t) s e).ncard / finrank ℚ K -
        posSum (A.minimum t) (Fintype.card d) ((s + S.mass * e) * t)| ≤ C := by
  obtain ⟨E,hE⟩ := rounds S d
  refine ⟨(Fintype.card d : ℝ) * loss (Fintype.card d) E, fun t s e => ?_⟩
  have h := MinkowskiLaws.log_count ((A.shift e).good t) (hE _ t) (s * t)
  rw [← box_exp, finrank_fintype_fun_eq_card, minHeight_eq] at h
  convert h using 3
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [A.minimum_shift e t (Finset.mem_range.mp hi), max_comm, sub_sub_eq_add_sub, ← add_mul]

variable {A} {γ : ℕ → ℝ}

omit [MinkowskiLaws.{0,0}] in
lemma HasLimits.pos_sum (h : A.HasLimits γ) (s : ℝ) :
    Tendsto (fun t => posSum (A.minimum t) (Fintype.card d) (s * t) / t)
      atTop (𝓝 (posSum γ (Fintype.card d) s)) := by
  simp_rw [posSum, Finset.sum_div]
  refine tendsto_finsetSum _ fun i hi => ?_
  refine (((slope_linear tendsto_id s).sub (h i (Finset.mem_range.mp hi))).max
    (tendsto_const_nhds (x := (0:ℝ)))).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  dsimp
  rw [← max_div_div_right ht, sub_div, zero_div]

lemma HasLimits.log_box (h : A.HasLimits γ) (s e : ℝ) :
    Tendsto (fun t => log (A.box (exp t) s e).ncard / t)
      atTop (𝓝 (finrank ℚ K * posSum γ (Fintype.card d) (s + S.mass * e))) := by
  obtain ⟨C,hC⟩ := A.log_box_estimate
  have hl := slope_congr tendsto_id (h.pos_sum (s + S.mass * e)) C
    (Eventually.of_forall (fun t => hC t s e))
  refine (hl.const_mul (finrank ℚ K : ℝ)).congr fun t => ?_
  have hn : (finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (finrank_pos (R := ℚ) (M := K)).ne'
  rw [← mul_div_assoc, mul_div_cancel₀ _ hn, id_eq]
lemma HasLimits.box_count (h : A.HasLimits γ) (s : ℝ) :
    HasCount (fun H => A.box H s) (finrank ℚ K * posSum γ (Fintype.card d) s) := by
  intro ε hε
  let a := (finrank ℚ K : ℝ) * posSum γ (Fintype.card d) s
  let f (e : ℝ) := (finrank ℚ K : ℝ) * posSum γ (Fintype.card d) (s + S.mass * e)
  have hc : Continuous f := by unfold f posSum; fun_prop
  have hf : f 0 = a := by simp [a,f]
  have ht : Tendsto f (𝓝[>] 0) (𝓝 a) := by rw [← hf]; exact hc.continuousWithinAt
  have ht' : Tendsto (fun e => f (-e)) (𝓝[>] 0) (𝓝 a) := by
    rw [← (show f (-0) = a from (neg_zero (G := ℝ)).symm ▸ hf)]
    exact (hc.comp continuous_neg).continuousWithinAt
  obtain ⟨δ,hδ,hl,hr⟩ : ∃ δ : ℝ, 0 < δ ∧ a - ε < f (-δ) ∧ f δ < a + ε :=
    ((eventually_mem_nhdsWithin).and ((ht'.eventually (lt_mem_nhds (sub_lt_self a hε))).and
      (ht.eventually (gt_mem_nhds (lt_add_of_pos_right a hε))))).exists
  refine ⟨δ,hδ,?_⟩
  rw [← map_exp_atTop, eventually_map]
  filter_upwards [lt_slope_eventually tendsto_id (h.log_box s _) hl,
    slope_lt_eventually tendsto_id (h.log_box s _) hr] with t hlo hup T hsub hsup
  have hT := (A.box_exp_finite t s δ).subset hsup
  have hp (e : ℝ) : 0 < ((A.box (exp t) s e).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (A.box_exp_finite t s e)).mpr (A.box_exp_nonempty t s e)
  refine ⟨hT,le_trans ?_ (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hT)),
    le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard hsup (A.box_exp_finite ..))) ?_⟩
  · rw [← exp_mul, mul_comm t, ← le_log_iff_exp_le (hp _)]
    exact hlo.le
  · rw [← exp_mul, mul_comm t, ← log_le_iff_le_exp (hp _)]
    exact hup.le

/-! ## Spans and conclusions -/

lemma StableHull.boxFace {U : Submodule K (d → K)} {s : ℝ}
    (hu : A.StableHull s U) (h : A.HasLimits γ) :
    HasBoxFace id A.box (finrank ℚ K) A.cost γ s U where
  toHasFace := hu.face h
  count := by
    rw [hu.score_eq h]
    exact h.box_count s
  upper := by
    obtain ⟨ε,hε,he⟩ := hu.upper
    obtain ⟨δ,hδ,hsl⟩ := S.exists_slack (lt_add_of_pos_right s hε)
    refine ⟨δ,hδ,?_⟩
    rw [← map_exp_atTop, eventually_map]
    have hle : s + S.mass * δ ≤ s + ε := by linarith
    filter_upwards [he, A.eventually_box_upper hle] with t he hle
    rw [Set.image_id]
    exact hle.trans he
  lower r hr := by
    have hlt (i) (hi : i < finrank K U) : γ i < r := by
      have hid := hi.trans_le (dim_le U)
      exact hr i hid ((hu.cut h hid).mpr hi)
    obtain ⟨a,ha,hlt'⟩ := room_before hlt
    obtain ⟨δ,hδ,hsl⟩ := S.exists_slack ha
    refine ⟨δ,hδ,?_⟩
    rw [← map_exp_atTop, eventually_map]
    have hsl' : a + S.mass * δ < r := by linarith
    filter_upwards [h.le_low (hu.cost h) hlt', A.eventually_box_lower hsl'] with t hl hr
    rw [Set.image_id]
    exact hl.trans hr

lemma HasLimits.faces (h : A.HasLimits γ) (s) : ∃ U, A.FaceConclusions γ s U := by
  obtain ⟨U,hu⟩ := h.stable s
  exact ⟨U,hu.boxFace h,hu⟩

lemma HasLimits.boxMinima (h : A.HasLimits γ) : HasBoxMinima id A.box γ where
  past i hi ε hε := by
    obtain ⟨δ,hδ,hsl⟩ := S.exists_slack (lt_add_of_pos_right (γ i) hε)
    have hsl' : γ i - ε + S.mass * δ ≤ γ i - δ := by linarith
    refine ⟨δ,hδ,?_⟩
    rw [← map_exp_atTop, eventually_map]
    filter_upwards [A.eventually_box_lower hsl, A.eventually_box_upper hsl',
      slope_lt_eventually tendsto_id (h i hi) (lt_add_of_pos_right _ hδ),
      lt_slope_eventually tendsto_id (h i hi) (sub_lt_self _ hδ)]
      with t hlow hupp hlt hgt
    rw [Set.image_id, Set.image_id]
    constructor
    · exact ((A.minimum_le_iff t hi).mp hlt.le).trans_le (Submodule.finrank_mono hlow)
    · exact (Submodule.finrank_mono hupp).trans
        (not_lt.mp fun hc => hgt.not_ge (A.minimum_le _ hc))

end TestSystem

theorem AdelicBoxTheorem.assemblyStep [Gauge.MinkowskiLaws.{0,0}] (p : PolygonTheorem) :
    AdelicBoxTheorem := by
  intro K _ _ S E hj d _ A hA
  obtain ⟨γ,h⟩ := ((p.equivs E).2.mp ((p.equivs E).1.mp hj)) d A hA
  exact ⟨γ,h,h.polygon,h.faces,h.boxMinima⟩

end OAI.NumberTheory.Transcendence.CurvePeriods
