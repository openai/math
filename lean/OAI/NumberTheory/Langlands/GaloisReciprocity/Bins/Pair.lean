module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bins.Random
public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreLaw
import OAI.NumberTheory.Langlands.RankStairScore
import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.PiScoreSpace
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.GaloisReciprocity.Bins.Gaps

/-!
# Grading realizes endpoint tangent distances

Paper 8, effective tangent bins. Endpoint version. Main theorem: `tendsto_grade_dist`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bins

open Combinatorics.Langlands

open MeasureTheory Set _root_.Filter Topology
open scoped ENNReal

section Single

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Normalized distance on rays from the common base Y, at time t. -/
@[expose] public def rayDist (Y D E : Score2 L) (t : ℝ) : ℝ :=
  dist (Y + D.scale t) (Y + E.scale t) / t

/-- Distance between endpoints after grading by the Y-staircase of b. -/
@[expose] public def grDist (b : Bins) (Y D E : Score2 L) : ℝ :=
  let g := (b.stair Y.toScore).grade
  dist (g.mapScore2 D) (g.mapScore2 E)

variable {Y : Score2 L} {b : Bins} {t B : ℝ}

theorem add_dist_le (X D Y E : Score2 L) :
    dist (X + D) (Y + E) ≤ dist X Y + dist D E := by
  simpa only [Score2.coneAdd_eq] using dist_coneAdd_le X D Y E

theorem scale_dist (D E : Score2 L) (ht : 0 < t) :
    dist (D.scale t) (E.scale t) = t * dist D E :=
  Score.d2_scale _ _ ht.le

theorem scalar_shift_dist (a : ℝ) (D E : Score2 L) :
    dist (Score2.constant a + D) (Score2.constant a + E) = dist D E := by
  have rf := D.realizes_fst E.toScore
  have rg := D.realizes_snd E.toScore
  have ra := (D.pairGrid E.toScore).realizes_constant a
  rw [Score2.dist_eq, Score2.dist_eq, Score2.toScore_add, Score2.toScore_add,
    Score2.toScore_constant, (ra.add rf).d2 (ra.add rg), rf.d2 rg]
  simp only [add_sub_add_left_eq_sub]

theorem scalar_near {a d : ℝ} (h : Y.InRange a (a + d)) :
    dist Y (Score2.constant a) ^ 2 ≤ rk (⊤ : L) * d^2 := by
  rw [Score2.dist_eq, Score2.toScore_constant,
    Y.realizes.d2 (Y.grid.realizes_constant a), Y.law_grid,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have he : ∫ _, d^2 ∂Y.law = rk (⊤ : L) * d^2 := by
    rw [integral_const, Score.law_real_univ, smul_eq_mul]
  rw [← he]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const _) ?_
  filter_upwards [Score.ae_mem_iff.mpr h] with x hx
  exact pow_le_pow_left₀ (sub_nonneg.mpr hx.1) (by linarith [hx.2]) _

-- In a product, if X is nearly layerwise scalar, addition by X is nearly isometric.
theorem box {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, CompleteLattice (M i)]
    [∀ i, Ranked (M i)] [∀ i, CutOK (M i)] (hm : rk (⊤ : (i : ι) → M i) = 1)
    (X : Score2 ((i : ι) → M i)) (a : ι → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hx : ∀ i, (X.coord i).InRange (a i) (a i + d))
    (D E : Score2 ((i : ι) → M i)) :
    dist D E ≤ dist (X + D) (X + E) + 2 * d := by
  let C : Score2 ((i : ι) → M i) := Score2.pi fun i => .constant (a i)
  have hC : dist X C ≤ d := by
    apply le_of_sq_le_sq _ hd
    rw [Score2.dist_sq_eq_sum]
    have hsum : (∑ i, rk (⊤ : M i) * d^2) = d^2 := by
      rw [rk_pi] at hm
      change (∑ i, rk (⊤ : M i)) = 1 at hm
      rw [← Finset.sum_mul, hm, one_mul]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hsum.le
    simpa only [C, Score2.coord_pi] using scalar_near (hx i)
  have he : dist (C + D) (C + E) = dist D E := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [Score2.dist_sq_eq_sum, Score2.dist_sq_eq_sum]
    simp only [Score2.coord_add, C, Score2.coord_pi, scalar_shift_dist]
  have near (F : Score2 ((i : ι) → M i)) : dist (X + F) (C + F) ≤ d :=
    (add_dist_le ..).trans (by simpa using hC)
  rw [← he, two_mul]
  exact (dist_triangle4_left (X + D) (X + E) _ _).trans
    (add_le_add le_rfl (add_le_add (near D) (near E)))

public theorem upper (hm : rk (⊤ : L) = 1) (fit : b.Fits Y.toScore) (ht : 0 < t)
    (D E : Score2 L) :
    b.grDist Y D E ≤ rayDist Y D E t + 2 * b.mesh / t := by
  let c := b.stair Y.toScore
  have hm' : rk (⊤ : c.Gr) = 1 := by
    rw [← c.grade.map_top, RankMono.rk_apply, hm, RankStair.grade_scale, one_mul]
  have hy : c.Compatible Y.toScore :=
    RankStair.compatible_of_ge fun i => ⟨_, (fit.stair_eq i).symm⟩
  have hbox := box hm' (c.grade.mapScore2 Y) (fun i => b.edge i.succ) b.mesh_pos.le
    (fun i => by
      rw [← b.step i]
      exact RankStair.coord_grade_inRange i (fit.stair_eq i.succ).le
        (fit.stair_eq i.castSucc).ge)
    (c.grade.mapScore2 (D.scale t)) (c.grade.mapScore2 (E.scale t))
  rw [← hy.grade_add₂, ← hy.grade_add₂, c.grade.mapScore2_scale, c.grade.mapScore2_scale,
    scale_dist _ _ ht] at hbox
  rw [rayDist, ← add_div, le_div_iff₀' ht]
  exact hbox.trans (add_le_add (c.dist_grade_le ..) le_rfl)

-- Only one endpoint needs a bounded approximant.
theorem lower (fit : b.Fits Y.toScore) (ht : 0 < t) (hB : 0 ≤ B)
    (hw : 2 * B * t < b.mesh)
    (D E D₀ : Score2 L) (hD : D₀.InRange (-B) B) :
    rayDist Y D E t ≤ b.grDist Y D E +
      4 * B * Real.sqrt (∑ i, Y.law (Ico (b.edge i) (b.edge i + 2 * B * t))).toReal +
      2 * dist D D₀ := by
  let c := b.stair Y.toScore
  have nw : 0 ≤ 2 * B * t := by positivity
  obtain ⟨Z, near, gap⟩ := b.exists_gaps Y nw hw
  have hz i : Z.ge (b.edge i) = c i :=
    (gap i _ (left_mem_Icc.mpr (le_add_of_nonneg_right nw))).trans (fit.stair_eq i).symm
  have hz' i : Z.ge (b.edge i + 2 * B * t) = c i :=
    (gap i _ (right_mem_Icc.mpr (le_add_of_nonneg_right nw))).trans (fit.stair_eq i).symm
  have compat : c.Compatible Z.toScore :=
    RankStair.compatible_of_ge fun i => ⟨_, hz i⟩
  have compatD : c.Compatible (Z + D₀.scale t).toScore :=
    RankStair.compatible_of_ge fun i => ⟨_, Score.ge_add_scale_of_gap ht hD (hz i) (hz' i)⟩
  have bnd : dist (Z + D₀.scale t) (Z + E.scale t) ≤ t * b.grDist Y D₀ E := by
    rw [← compatD.dist_grade, compat.grade_add₂, compat.grade_add₂]
    refine (add_dist_le ..).trans ?_
    rw [dist_self, zero_add, c.grade.mapScore2_scale, c.grade.mapScore2_scale, scale_dist _ _ ht]
    exact le_rfl
  have tri : b.grDist Y D₀ E ≤ dist D D₀ + b.grDist Y D E := by
    rw [dist_comm D D₀]
    exact (dist_triangle _ (c.grade.mapScore2 D) _).trans
      (add_le_add (c.dist_grade_le ..) le_rfl)
  rw [rayDist, div_le_iff₀ ht]
  refine (dist_triangle4_left (Z + D₀.scale t) (Z + E.scale t) _ _).trans ?_
  refine (add_le_add bnd (add_le_add (add_dist_le ..) (add_dist_le ..))).trans ?_
  rw [dist_self, scale_dist _ _ ht, dist_comm D₀ D]
  linarith only [near, mul_le_mul_of_nonneg_left tri ht.le]

omit [CutOK L] in
theorem widen {a b' R : ℝ} (h : Y.InRange a b') (ha : -R ≤ a) (hb : b' ≤ R) :
    Y.InRange (-R) R :=
  ⟨(Score.constant_mono ha).trans h.1, h.2.trans (Score.constant_mono hb)⟩

end Single

variable {I : Type*} {L : I → Type*} [∀ i, CompleteLattice (L i)]
  [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  {U : UFrame I}

/-- Approximable uniformly by bounded scores, along U. -/
@[expose] public def Approx (U : UFrame I) (D : ∀ i, Score2 (L i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ᶠ i in U.f,
    ∃ F : Score2 (L i), F.InRange (-B) B ∧ dist (D i) F < ε

variable (Y D E : ∀ i, Score2 (L i))

omit [∀ i, CutOK (L i)] in
public theorem eventually_fits (hy : ∀ᶠ i in U.f, (Y i).Bounded) :
    ∀ᶠ j in random U, j.2.Fits (Y j.1).toScore := by
  apply eventually_random_of_forall
  refine .of_forall fun _ => hy.mono fun i ⟨a, b, hi⟩ => ?_
  exact ⟨max (-a) b, fun _ _ hc =>
    hc.fits (widen hi (neg_le.mp (le_max_left ..)) (le_max_right ..))⟩

-- Choose t after the mesh and cost tolerance. Boundary errors are then small.
theorem eventually_lower_t (hm : ∀ᶠ i in U.f, rk (⊤ : L i) = 1)
    (B : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {P : ℝ → I → Prop} (hp : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ i in U.f, P t i) :
    ∀ᶠ j in random U, ∃ t > (0 : ℝ), 2 * B * t < j.2.mesh ∧ P t j.1 ∧
      4 * B * Real.sqrt
        (∑ k, (Y j.1).law (Ico (j.2.edge k) (j.2.edge k + 2 * B * t))).toReal < δ := by
  have hs : Tendsto (fun x : ℝ≥0∞ => 4 * B * Real.sqrt x.toReal) (𝓝 0) (𝓝 0) := by
    simpa using ((ENNReal.continuousAt_toReal (by simp : 0 ≠ ∞)).tendsto.sqrt.const_mul
      (4 * B))
  obtain ⟨η, hη, heta⟩ := nhds_bot_basis.eventually_iff.mp
    (hs.eventually (gt_mem_nhds hδ))
  apply eventually_random.mpr
  filter_upwards [eventually_mem_nhdsWithin] with d hd
  change 0 < d at hd
  refine ⟨η, hη, fun ε he => ?_⟩
  have hw : Tendsto (fun t => 2 * B * t) (𝓝[>] 0) (𝓝 0) := by
    have id' : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using id'.const_mul (2 * B)
  have hw' := ENNReal.tendsto_ofReal hw
  rw [ENNReal.ofReal_zero] at hw'
  obtain ⟨t, ht, hd', he', hpt⟩ := (eventually_mem_nhdsWithin.and <|
    (hw.eventually (gt_mem_nhds hd)).and <| (hw'.eventually (gt_mem_nhds he)).and hp).exists
  filter_upwards [hpt, hm] with i hpi hmi
  have hmu : (Y i).law univ = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (Y i).law univ)]
    rw [← Measure.real, Score.law_real_univ, hmi, ENNReal.ofReal_one]
  have hc := band_cost (Y i).law (2 * B * t)
  refine ⟨0, _, hc.1.aemeasurable, ?_, ?_⟩
  · rw [hc.2, hmu, mul_one]
    exact he'
  · intro b hb _ cost
    exact ⟨t, ht, hb.symm ▸ hd', hpi, heta cost⟩

/-- Distances of graded endpoint scores converge to tangent distances. -/
public theorem tendsto_grade_dist (hm : ∀ᶠ i in U.f, rk (⊤ : L i) = 1)
    (hy : ∀ᶠ i in U.f, (Y i).Bounded)
    (hd : Approx U D) {r : ℝ}
    (htan : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ i in U.f,
      |rayDist (Y i) (D i) (E i) t - r| < ε) :
    Tendsto (fun j => j.2.grDist (Y j.1) (D j.1) (E j.1)) (random U) (𝓝 r) := by
  have fit := eventually_fits Y hy
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let δ := (r - a) / 4
    have hδ : 0 < δ := by unfold δ; linarith
    obtain ⟨b, hb⟩ := hd _ hδ
    let B := max 0 b
    have bB : b ≤ B := le_max_right ..
    have hl := eventually_lower_t Y hm B hδ (htan _ hδ)
    filter_upwards [fit, (tendsto_fst U).eventually hb, hl] with
      j fit ⟨F, hF, df⟩ ⟨t, ht, hw, hr, hs⟩
    have hlow := lower fit ht (le_max_left ..) hw (D _) (E _) F (widen hF (neg_le_neg bB) bB)
    have hδ' : 4 * δ = r - a := by unfold δ; ring
    linarith only [hlow, df, (abs_lt.mp hr).1, hs, hδ']
  · intro a ha
    have hδ : 0 < (a - r) / 2 := by linarith
    obtain ⟨t, ht, hr⟩ := (eventually_mem_nhdsWithin.and (htan _ hδ)).exists
    have hlim : Tendsto (fun j => 2 * j.2.mesh / t) (random U) (𝓝 0) := by
      simpa using ((tendsto_mesh U).const_mul 2).div_const t
    filter_upwards [fit, (tendsto_fst U).eventually (hm.and hr),
      hlim.eventually (gt_mem_nhds hδ)] with j fit ⟨hm, hr⟩ h
    linarith only [upper hm fit ht (D _) (E _), (abs_lt.mp hr).2, h]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bins
