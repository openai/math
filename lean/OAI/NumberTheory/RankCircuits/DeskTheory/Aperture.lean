module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Gaussian
public import OAI.NumberTheory.RankCircuits.DeskTheory.API

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open ProbabilityTheory MeasureTheory Filter Topology Spectrum
open scoped RealInnerProductSpace Classical

namespace Aperture
open Gaussian

variable {S : Scene} (F : Frame S) (N : Finset F.M)

/-- Two parallel rows along the wall directions; plus two central
positions. -/
def tips (t u b : ℝ) : Finset F.M :=
  insert (b • F.H) <| insert 0 <|
    N.image (fun n => t • n) ∪ N.image (fun n => t • n + u • F.H)

lemma nonempty (t u b) : (tips F N t u b).Nonempty :=
  Finset.insert_nonempty ..

def rise (q : F.M) := max 0 q.fst

private lemma max_heights (y h : ℝ) (hh : 0 ≤ h) (q : F.M) (z : ℝ) :
    y + h * rise F q ≤ z ↔ y ≤ z ∧ y + h*q.fst ≤ z := by
  rw [rise, mul_max_of_nonneg _ _ hh, add_max, mul_zero, add_zero, max_le_iff]

private lemma tips_le (t u b : ℝ) (hu : 0 ≤ u) (hb : 0 ≤ b) (q : F.M) (z) :
    support (tips F N t u b) q ≤ z ↔
      b * rise F q ≤ z ∧ ∀ n ∈ N, t*⟪n,q⟫ + u * rise F q ≤ z := by
  rw [support_le (nonempty ..)]
  rw [← zero_add (b * rise F q), max_heights _ _ b hb]
  simp only [tips, Finset.forall_mem_insert, Finset.forall_mem_union,
    Finset.forall_mem_image, inner_add_left, real_inner_smul_left, Frame.inner_H,
    inner_zero_left, zero_add, max_heights _ _ u hu, forall_and, and_assoc]
  exact and_left_comm

private def diff (t u b : ℝ) (q : F.M) :=
  support (tips F N t u b) q - t * support (insert 0 N) q

private lemma supp_bounds (q : F.M) :
    0 ≤ support (insert 0 N) q ∧ ∀ n ∈ N, ⟪n,q⟫ ≤ support (insert 0 N) q :=
  ⟨(inner_zero_left q).symm.le.trans (le_support (Finset.mem_insert_self ..) q),
   fun _ h => le_support (Finset.mem_insert_of_mem h) q⟩

private lemma bound {t u b : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hb : 0 ≤ b) (q : F.M) :
    ‖diff F N t u b q‖ ≤ max b u * rise F q := by
  have rp : 0 ≤ rise F q := le_max_left ..
  have nn : 0 ≤ diff F N t u b q := by
    have e := (tips_le F N t u b hu hb q _).mp le_rfl
    obtain ⟨n,r,h⟩ := attains (Finset.insert_nonempty 0 N) q
    rw [diff, sub_nonneg, h]
    rcases Finset.mem_insert.mp r with rfl|hn
    · rw [inner_zero_left,mul_zero]; exact (mul_nonneg hb rp).trans e.1
    · exact (le_add_of_nonneg_right (mul_nonneg hu rp)).trans (e.2 n hn)
  obtain ⟨p,m⟩ := supp_bounds F N q
  rw [Real.norm_of_nonneg nn, diff, sub_le_iff_le_add', tips_le _ _ _ _ _ hu hb]
  constructor
  · exact (mul_le_mul_of_nonneg_right (le_max_left ..) rp).trans
      (le_add_of_nonneg_left (mul_nonneg ht p))
  · exact fun _ r => add_le_add (mul_le_mul_of_nonneg_left (m _ r) ht)
      (mul_le_mul_of_nonneg_right (le_max_right ..) rp)

private lemma shadow {u b : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) (q : F.M)
    (back : ∀ n ∈ N, ⟪n,q⟫ < 0) :
    ∀ᶠ t in atTop, diff F N t u b q = b * rise F q := by
  have zero : support (insert 0 N) q = 0 := by
    refine le_antisymm ?_ (supp_bounds F N q).1
    rw [support_le (Finset.insert_nonempty ..),Finset.forall_mem_insert]
    exact ⟨(inner_zero_left q).le,fun n r => (back n r).le⟩
  have ev : ∀ᶠ t in atTop, ∀ n ∈ (N : Set F.M),
      t*⟪n,q⟫ + u*rise F q ≤ b*rise F q := by
    refine (eventually_all_finite N.finite_toSet).mpr fun n r => ?_
    filter_upwards [eventually_ge_atTop ((u*rise F q-b*rise F q)/(-⟪n,q⟫))] with t ht
    linarith only [(div_le_iff₀ (neg_pos.mpr (back n r))).mp ht]
  filter_upwards [ev] with t e
  rw [diff,zero,mul_zero,sub_zero]
  exact le_antisymm ((tips_le _ _ _ _ _ hu hb ..).mpr ⟨le_rfl,e⟩)
    ((tips_le F N t u b hu hb q _).mp le_rfl).1

private lemma lit {u b : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) (q : F.M)
    (pos : 0 < support (insert 0 N) q) :
    ∀ᶠ t in atTop, diff F N t u b q = u * rise F q := by
  filter_upwards [eventually_ge_atTop 0,
    eventually_ge_atTop ((b*rise F q-u*rise F q)/support (insert 0 N) q)] with t ht e
  rw [diff, sub_eq_iff_eq_add']
  apply le_antisymm
  · rw [tips_le _ _ _ _ _ hu hb]
    exact ⟨sub_le_iff_le_add.mp ((div_le_iff₀ pos).mp e),
      fun _ r => add_le_add (mul_le_mul_of_nonneg_left ((supp_bounds F N q).2 _ r) ht) le_rfl⟩
  · obtain ⟨n,r,z⟩ := attains (Finset.insert_nonempty 0 N) q
    rcases Finset.mem_insert.mp r with rfl|r
    · rw [z,inner_zero_left] at pos
      exact (lt_irrefl _ pos).elim
    rw [z]
    exact ((tips_le F N t u b hu hb q _).mp le_rfl).2 n r

def screen (q : F.M) : ℝ :=
  (chamber F N).indicator (fun q => q.fst) q

private lemma diff_lim (n0 : 0 ∉ N) {u b : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) :
    ∀ᵐ q ∂stdGaussian F.M, Tendsto (fun t => diff F N t u b q)
      atTop (𝓝 (u*(rise F q - screen F N q) + b*screen F N q)) := by
  have ae : ∀ᵐ q ∂stdGaussian F.M, ∀ n ∈ (N : Set F.M), ⟪n,q⟫ ≠ 0 :=
    (eventually_all_finite N.finite_toSet).mpr fun n r =>
      projection_ae (by rintro rfl; exact n0 r)
  filter_upwards [ae] with q nz
  refine tendsto_const_nhds.congr' ?_
  by_cases back : ∀ n ∈ N, ⟪n,q⟫ < 0
  · have eq : screen F N q = rise F q := by
      rcases le_or_gt q.fst 0 with h|h
      · rw [screen, Set.indicator_of_notMem (show q ∉ chamber F N from
          fun e => h.not_gt e.1), rise,max_eq_left h]
      · rw [screen, Set.indicator_of_mem (show q ∈ chamber F N from ⟨h,back⟩),
          rise,max_eq_right h.le]
    filter_upwards [shadow F N hu hb q back] with t e
    rw [e,eq,sub_self,mul_zero,zero_add]
  · have eq : screen F N q = 0 :=
      Set.indicator_of_notMem (show q ∉ chamber F N from fun e => back e.2) _
    push Not at back
    obtain ⟨n,r,p⟩ := back
    have pos := (p.lt_of_ne (nz n r).symm).trans_le ((supp_bounds F N q).2 n r)
    filter_upwards [lit F N hu hb q pos] with t e
    rw [e,eq,sub_zero,mul_zero,add_zero]

lemma measurableSet_chamber : MeasurableSet (chamber F N) := by
  have fst : Continuous (fun q : F.M => q.fst) := by
    simp_rw [← F.inner_H]
    fun_prop
  have e : chamber F N = {q : F.M | 0 < q.fst} ∩
      ⋂ n : N, {q : F.M | ⟪(n:F.M),q⟫ < 0} := by
    ext
    simp [chamber]
  rw [e]
  exact (measurableSet_lt measurable_const fst.measurable).inter
    (.iInter (fun n => measurableSet_lt (by fun_prop) measurable_const))

def litWeight : ℝ :=
  Real.sqrt (2*Real.pi) * ∫ q, rise F q - screen F N q ∂stdGaussian F.M

theorem tips_limit (n0 : 0 ∉ N) {u b : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) :
    Tendsto (fun t => gwidth (tips F N t u b) - t*gwidth (insert 0 N)) atTop
      (𝓝 (u * litWeight F N + b * chamberWeight F N)) := by
  let μ := stdGaussian F.M
  have fst : Integrable (fun q : F.M => q.fst) μ := by
    simp_rw [← F.inner_H]
    exact integ _
  have r : Integrable (rise F) μ := (integrable_const _).sup fst
  have s : Integrable (screen F N) μ := fst.indicator (measurableSet_chamber F N)
  let k := Real.sqrt (2*Real.pi)
  have eq (t) : gwidth (tips F N t u b) - t*gwidth (insert 0 N) =
      k * ∫ q, diff F N t u b q ∂μ := by
    unfold diff k μ
    rw [width_eq,width_eq,integral_sub (integrable _) ((integrable _).const_mul t),
      integral_const_mul]
    ring
  have hz : u * litWeight F N + b * chamberWeight F N =
      k * ∫ q, u * (rise F q - screen F N q) + b * screen F N q ∂μ := by
    rw [integral_add ((r.sub' s).const_mul u) (s.const_mul b), integral_const_mul,
      integral_const_mul]
    have si : (∫ q, screen F N q ∂μ) = ∫ q in chamber F N, q.fst ∂μ :=
      integral_indicator (measurableSet_chamber F N)
    rw [si]
    unfold litWeight chamberWeight k μ
    ring
  rw [hz]
  simp_rw [eq]
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (r.const_mul (max b u)) (diff_lim F N n0 hu hb))
  · exact Eventually.of_forall fun t => ((integrable (tips F N t u b)).sub
      ((integrable (insert 0 N)).const_mul t)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact Eventually.of_forall (bound F N ht hu hb)

lemma tips_zero (t b) :
    tips F N t 0 b = insert (b • F.H) (insert 0 (N.image (fun n => t • n))) := by
  simp only [tips, zero_smul, add_zero, Finset.union_idempotent]

def rays (t : ℝ) := insert 0 (N.image (fun n => t • n))

lemma margin (n0 : 0 ∉ N) :
    Tendsto (fun t => gwidth (insert F.H (rays F N t)) - gwidth (rays F N t))
      atTop (𝓝 (chamberWeight F N)) := by
  have lim := (tips_limit F N n0 le_rfl zero_le_one).sub
    (tips_limit F N n0 le_rfl le_rfl)
  simpa only [rays,tips_zero,one_smul,zero_smul,Finset.insert_idem,sub_sub_sub_cancel_right,
    zero_mul,zero_add,one_mul,sub_zero] using lim

end Aperture

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
