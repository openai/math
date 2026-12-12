module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PanelEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.DyadicRefinement
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.Speed
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.ApproximationData
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EdgeTransitions
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.VelocityLimits
import all OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Doubles
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.TriangleComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.SubdivisionBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SmoothMetrics
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MeshDensities
import OAI.NumberTheory.Transcendence.TensorRate.Copy.Kirszbraun
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Regridding

Tools for the strong approximation theorem. Interpolate on the
standard triangle using Kirszbraun. On regridding to finer scales,
we get an upper bound for energy by discrete energy. The latter
recovers true energy in the limit on sampling a Lipschitz map.
(Private import-all above to reuse histogram and crop_over from MeshGluing.Harvest.)
Here all energy is Dirichlet, Euclidean metric; this suffices, due
to the simultaneity criterion in PulseLower.

We then pass to equivariant interpolated fields (`rebuild`), and
choose fields to approximate samples and hit energy targets at good
scales (`approve`).

Refactored for Masque: stopping-level argument works with more
general “lifts” and any supplier of the interpolated fields.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.Recovery

open MetricMesh OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Set MeasureTheory
open scoped Topology NNReal unitInterval

universe u

section

variable {X : Type u} [MetricSpace X]
variable {L : ℝ≥0} {f g : ℂ → X} {n : ℕ}

/-- Single triangle Dirichlet energy. -/
def single (f : ℂ → X) : ℝ := energy (fun _ => 1) f patch

/-- Sum of leg lengths, for control of Lipschitz constant. -/
def legs (f : ℂ → X) := dist (f 1) (f 0) + dist (f Complex.I) (f 0)

/-- Half sum of squared leg lengths, for control of energy. -/
def rate (f : ℂ → X) := (dist (f 1) (f 0) ^ 2 + dist (f Complex.I) (f 0) ^ 2) / 2

lemma legs_nonneg (f : ℂ → X) : 0 ≤ legs f := by unfold legs; positivity

def Span (K : ℝ≥0) (n : ℕ) (f : ℂ → X) : Prop :=
  ∀ p : Panel n, legs (f ∘ p.map) ≤ K * MetricMesh.step n

def discrete (n : ℕ) (f : ℂ → X) : ℝ :=
  volume.real patch * ∑ p : Panel n, rate (f ∘ p.map)

private lemma leg_bounds (hf : LipschitzOnWith L f patch) :
    dist (f 1) (f 0) ≤ L ∧ dist (f Complex.I) (f 0) ≤ L := by
  have h (z : ℂ) (hz : z ∈ patch) (e : ‖z‖ = 1) : dist (f z) (f 0) ≤ L := by
    simpa [e] using hf.dist_le_mul z hz 0 zero_mem_patch
  exact ⟨h 1 (corner_mem 1) norm_one, h _ (corner_mem 2) Complex.norm_I⟩

lemma span (hf : LipschitzOnWith L f patch) (n : ℕ) :
    Span (L + L) n f := by
  intro p
  obtain ⟨a, b⟩ := leg_bounds ((Panel.lip_iff n).mp hf p)
  simpa only [legs, NNReal.coe_mul, NNReal.coe_add,
    Real.coe_toNNReal _ (step_pos n).le, add_mul] using add_le_add a b

private lemma rate_bound (hf : LipschitzOnWith L f patch) : ‖rate f‖ ≤ (L : ℝ) ^ 2 := by
  obtain ⟨a, b⟩ := leg_bounds hf
  rw [rate, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by norm_num), mul_two]
  gcongr

variable [Space X]

/-- Interpolant controlled by corner values. -/
structure Fill (f g : ℂ → X) : Prop where
  origin : g 0 = f 0
  line (i j : Fin 3) (t : I) :
    g ((1 - (t : ℝ)) • corner i + (t : ℝ) • corner j) =
      chord (f (corner i)) (f (corner j)) t
  lip : LipschitzOnWith (legs f).toNNReal g patch
  cost : single g ≤ volume.real patch * rate f

lemma Fill.congr {g' : ℂ → X} (h : Fill f g) (e : EqOn g' g patch) : Fill f g' where
  origin := (e zero_mem_patch).trans h.origin
  line i j t := (e (convex_patch (corner_mem i) (corner_mem j)
    (unitInterval.one_minus_nonneg t) (unitInterval.nonneg t) (by ring))).trans (h.line i j t)
  -- As in MetricMesh.FaceLip.congr
  lip x hx y hy := by rw [e hx, e hy]; exact h.lip hx hy
  cost := by
    have : single g' = single g :=
      energy_congr_dist interior_ae_patch.symm (fun x hx y hy => by rw [e hx, e hy])
    exact this.trans_le h.cost

/-- Reconstruction criterion. -/
def Rebuilt (n : ℕ) (f g : ℂ → X) : Prop :=
  ∀ p : Panel n, Fill (f ∘ p.map) (g ∘ p.map)

lemma Rebuilt.sound [MeshCosts.Pan.{u}] [CompleteSpace X]
    (h : Rebuilt n f g) (b : Span L n f) :
    LipschitzOnWith L g patch ∧ single g ≤ discrete n f := by
  have hl := (Panel.lip_iff n).mpr fun p =>
    (h p).lip.weaken (show _ ≤ L * _ from Real.toNNReal_le_iff_le_coe.mpr (by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (step_pos n).le]
      exact b p))
  refine ⟨hl, ?_⟩
  have : Nonempty X := ⟨f 0⟩
  rw [single, ← MeshCosts.Pan.energy MeshCosts.good_one ⟨_, hl⟩ n, discrete, Finset.mul_sum]
  exact Finset.sum_le_sum (fun p _ => (h p).cost)

/-! ## Interpolation -/

omit [Space X] in
private lemma comparison (f : ℂ → X) :
    ∃ a : Op, ‖a‖ ≤ legs f ∧
      ∀ i j, dist (f (corner i)) (f (corner j)) = dist (a (corner i)) (a (corner j)) := by
  obtain ⟨o, x, y, h1, h2, h3⟩ := Scenes.cn_characterization.exists_comparison (f 0) (f 1) (f Complex.I)
  -- As in Vec.plane; translate the comparison triangle by -o.
  let a : Op := Complex.reCLM.smulRight (x - o) + Complex.imCLM.smulRight (y - o)
  have hx : a 1 = x - o := by simp [a]
  have hy : a Complex.I = y - o := by simp [a]
  refine ⟨a, (norm_add_le ..).trans ?_, ?_⟩
  · rw [legs, dist_comm (f 1), dist_comm (f Complex.I), h1, h2]
    simp [ContinuousLinearMap.norm_smulRight_apply, ← dist_eq_norm, dist_comm]
  intro i j
  have hxy : dist (f 1) (f Complex.I) = dist (a 1) (a Complex.I) := by
    rw [h3, hx, hy, dist_sub_right]
  have ux : dist (f 0) (f 1) = dist (a 0) (a 1) := by
    rw [h1, hx, map_zero, dist_zero_left, ← dist_eq_norm, dist_comm]
  have uy : dist (f 0) (f Complex.I) = dist (a 0) (a Complex.I) := by
    rw [h2, hy, map_zero, dist_zero_left, ← dist_eq_norm, dist_comm]
  have flip {x y} (h : dist (f x) (f y) = dist (a x) (a y)) :
      dist (f y) (f x) = dist (a y) (a x) := by rw [dist_comm, h, dist_comm]
  fin_cases i <;> fin_cases j
  · simp
  · exact ux
  · exact uy
  · exact flip ux
  · simp
  · exact hxy
  · exact flip uy
  · exact flip hxy
  · simp

omit [Space X] in
private lemma upper (a : Op) (h : ∀ x y, dist (g x) (g y) ≤ dist (a x) (a y)) :
    single g ≤ volume.real patch * ((‖a 1‖ ^ 2 + ‖a Complex.I‖ ^ 2) / 2) := by
  unfold single energy
  rw [← smul_eq_mul, ← setIntegral_const]
  refine integral_mono_of_nonneg (.of_forall (dirichlet_nonneg _ _))
    (integrableOn_const isCompact_patch.measure_ne_top) (.of_forall fun z => ?_)
  have ha : HasQAt a (quad (qField a z)) z := by
    rw [qField_of_hasFDerivAt a.hasFDerivAt]
    exact (HasMDAt.of_hasFDerivAt a.hasFDerivAt).hasQAt.congr_q
      fun v => (quad_adjoint_comp_self a v).symm
  apply (dirichlet_mono ha (.of_forall fun y => h y z)).trans
  rw [dirichlet, qField_of_hasFDerivAt a.hasFDerivAt, dens_one, Op.tr_eq,
    quad_adjoint_comp_self, quad_adjoint_comp_self]

-- As in ClearSky/Pillars/Apex extend, using FactorsThrough here.
-- The indexed version also arises internally (privately) in Bail.Kirsz itself.
private lemma short [CompleteSpace X] [Nonempty X] {ι : Type*} (p : ι → ℂ) (q : ι → X)
    (h : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j)) :
    ∃ b : ℂ → X, (∀ x y, dist (b x) (b y) ≤ dist x y) ∧ ∀ i, b (p i) = q i := by
  have hf : q.FactorsThrough p :=
    fun _ _ e => dist_le_zero.mp ((h ..).trans_eq (by rw [e, dist_self]))
  obtain ⟨c, rfl⟩ := (Function.factorsThrough_iff _).mp hf
  have hc : LipschitzOnWith 1 c (range p) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    simpa using h i j
  obtain ⟨b, hb, e⟩ := OAI.NumberTheory.Transcendence.TensorRate.Copy.Kirszbraun.extend hc
  exact ⟨b, fun x y => by simpa using hb.dist_le_mul x y, fun i => e (mem_range_self i)⟩

lemma exists_fill [CompleteSpace X] (f : ℂ → X) : ∃ g, Fill f g := by
  have : Nonempty X := ⟨f 0⟩
  obtain ⟨a, ha, e⟩ := comparison f
  obtain ⟨b, hb, hf⟩ := short (fun i => a (corner i)) (fun i => f (corner i)) (fun i j => (e i j).le)
  refine ⟨b ∘ a, hf 0, fun i j t => ?_, ?_, ?_⟩
  · -- As in OAI.NumberTheory.Transcendence.TensorRate Rates Antipodal (chord).
    rw [Function.comp_apply, map_add, map_smul, map_smul,
      ← AffineMap.lineMap_apply_module]
    apply eq_chord
    · rw [e i j, ← hf i]
      exact (hb _ _).trans_eq (by rw [dist_lineMap_left, Real.norm_of_nonneg t.2.1])
    · rw [e i j, ← hf j]
      exact (hb _ _).trans_eq (by rw [dist_lineMap_right,
        Real.norm_of_nonneg (unitInterval.one_minus_nonneg t)])
  · refine LipschitzOnWith.of_dist_le_mul (fun x _ y _ => (hb _ _).trans ?_)
    rw [Real.coe_toNNReal _ (legs_nonneg _)]
    exact (a.lipschitzWith.dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right ha dist_nonneg)
  · apply (upper a (fun x y => hb (a x) (a y))).trans
    have x : dist (f 1) (f 0) = dist (a 1) (a 0) := e 1 0
    have y : dist (f Complex.I) (f 0) = dist (a Complex.I) (a 0) := e 2 0
    rw [rate, x, y, map_zero, dist_zero_right, dist_zero_right]

/-! ## Discrete convergence -/

omit [Space X] in
lemma fixed (hf : LipschitzOnWith L f patch)
    {J : Type*} {l : Filter J} {Y : J → Type*} [∀ j, MetricSpace (Y j)]
    {u : ∀ j, ℂ → Y j}
    (h : ∀ x y, Tendsto (fun j => dist (u j x) (u j y)) l (𝓝 (dist (f x) (f y))))
    (n : ℕ) :
    Tendsto (fun j => discrete n (u j)) l (𝓝 (discrete n f)) ∧
      ∀ᶠ j in l, Span (L + L + 1) n (u j) := by
  constructor
  · unfold discrete rate
    refine (tendsto_finsetSum _ (fun p _ => ?_)).const_mul _
    exact (((h _ _).pow 2).add ((h _ _).pow 2)).div_const _
  · unfold Span
    refine eventually_all.mpr fun p => ?_
    have t : Tendsto (fun j => legs (u j ∘ p.map)) l (𝓝 (legs (f ∘ p.map))) :=
      (h _ _).add (h _ _)
    refine t.eventually (ge_mem_nhds ((span hf n p).trans_lt ?_))
    exact mul_lt_mul_of_pos_right (by simp) (step_pos n)

lemma plate_patch : Plate patch := ⟨isCompact_patch, interior_ae_patch.symm⟩

private noncomputable def reading (f : ℂ → X) (n : ℕ) (z : ℂ) :=
  rate (f ∘ (MeshCosts.over n z).map) / MetricMesh.step n ^ 2

omit [Space X] in
private lemma reading_bound (hf : LipschitzOnWith L f patch) (n : ℕ) (z : ℂ) :
    ‖reading f n z‖ ≤ (L : ℝ) ^ 2 := by
  rw [reading, norm_div, Real.norm_of_nonneg (sq_nonneg _),
    div_le_iff₀ (sq_pos_of_pos (step_pos _))]
  exact (rate_bound ((Panel.lip_iff n).mp hf _)).trans_eq (by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (step_pos n).le, mul_pow])

private lemma reading_limit {z : ℂ}
    (hc : ∀ n, MeshGluing.Crop patch z (MetricMesh.step n) (MeshCosts.over n z).map)
    (h : HasMDAt f (speed f z) z) :
    Tendsto (fun n => reading f n z) atTop (𝓝 (dirichlet (fun _ => 1) f z)) := by
  -- Same factorization setup as Readout's Digest step; here do not
  -- have completeness of X.
  obtain ⟨E, _, _, A, hA, hN⟩ := h.representation
  have := FiniteDimensional.of_surjective A hA
  let e := (stdOrthonormalBasis ℝ E).repr
  let l := e.toContinuousLinearMap.comp A.toContinuousLinearMap
  have hl (v) : speed f z v = ‖l v‖ := (hN v).trans (e.norm_map _).symm
  have ht := tendsto_nhdsWithin_iff.mpr ⟨tendsto_step, .of_forall (show ∀ n, MetricMesh.step n ∈ Ioi 0
    from step_pos)⟩
  have key (v) : Tendsto (fun n =>
      dist (f ((MeshCosts.over n z).map v)) (f ((MeshCosts.over n z).map 0)) ^ 2 / MetricMesh.step n ^ 2)
      atTop (𝓝 (quad (qField f z) v)) := by
    simpa only [map_zero, dist_zero_right, ← hl, speed_sq, div_pow]
      using (MeshGluing.crop_limit (h.congr_speed hl) isCompact_patch hc ht v 0).pow 2
  rw [dirichlet, dens_one, Op.tr_eq]
  refine (((key 1).add (key Complex.I)).div_const 2).congr fun n => ?_
  rw [reading, rate, ← add_div, div_right_comm]
  rfl

/-- Discrete energies recover Dirichlet energy. See MeshGluing.Harvest for
a related argument for costs. -/
lemma tendsto_discrete (hf : LipschitzOnWith L f patch) :
    Tendsto (fun n => discrete n f) atTop (𝓝 (single f)) := by
  have hist n := MeshGluing.histogram (fun p : Panel n => rate (f ∘ p.map))
  have hc (n) : (∫ z in patch, reading f n z) = discrete n f := by
    simpa only [reading, discrete, tsum_fintype] using (hist n).2
  unfold single energy
  simp_rw [← hc]
  refine tendsto_integral_of_dominated_convergence (fun _ => (L : ℝ) ^ 2)
    (fun n => (hist n).1.aestronglyMeasurable)
    (integrableOn_const isCompact_patch.measure_ne_top)
    (fun n => .of_forall (reading_bound hf n)) ?_
  filter_upwards [ae_restrict_mem measurableSet_patch, plate_patch.md hf] with z hz hm
  exact reading_limit (fun n => MeshGluing.crop_over n hz) hm

/-! ## Equivariant gluing

We use edge transitions (MeshCosts.Thread) to compare the chord values of
interpolants on adjacent triangles. Then descend these interpolation
values to actual fields, via an auxiliary choice of a set-theoretic
trivialization.
-/

open SurfaceMetric

variable {A S T : Type} [TopologicalSpace S] [TopologicalSpace T]
  {p : A → ℂ → S} {q : T → S} {ℓ : A → ℂ → T}

lemma transitive (h : Reg q ∨ IsHomeomorph q) {x y : T} (e : q x = q y) :
    ∃ γ : deck q, γ.val x = y := h.elim (·.transitive e) (fun a => ⟨1, a.injective e⟩)

-- As in SurfaceMetric.DeckQuotients, extended to homeomorphisms as well
-- (to handle possibly disconnected challenge tests). Short adaptation
-- to keep imports down.
lemma deck_ext (hq : Reg q ∨ IsHomeomorph q)
    {γ δ : deck q} {x : T} (h : γ.val x = δ.val x) : γ = δ := by
  apply Subtype.ext
  have eqn : q ∘ γ.val = q ∘ δ.val :=
    funext fun y => (deck_act γ y).trans (deck_act δ y).symm
  apply DFunLike.coe_injective
  rcases hq with hp | hp
  · have := hp.connected
    exact hp.cover.eq_of_comp_eq γ.val.continuous δ.val.continuous eqn x h
  · exact funext fun y => hp.injective (congrFun eqn y)

/-- Auxiliary trivialization. -/
structure Phase (q : T → S) where
  base : S → T
  tag : T → deck q
  spec (x) : (tag x).val (base (q x)) = x
  mul (γ : deck q) (x) : tag (γ.val x) = γ * tag x

lemma phase (h : Reg q ∨ IsHomeomorph q) : Nonempty (Phase q) := by
  have hs : Function.Surjective q := h.elim Reg.surj IsHomeomorph.surjective
  choose b hb using hs
  choose a ha using fun x => transitive h (hb (q x))
  refine ⟨⟨b, a, ha, fun γ x => deck_ext h ((ha _).trans ?_)⟩⟩
  rw [deck_act (p := q)]
  exact (congrArg γ.val (ha x)).symm

variable {M : Mesh A} {ρ : deck q →* (X ≃ᵢ X)} {u : T → X}

omit [Space X] [TopologicalSpace S] in
lemma Phase.equivariant (a : Phase q) (ρ : deck q →* (X ≃ᵢ X)) (b : S → X) :
    Equivariant ρ (fun x => ρ (a.tag x) (b (q x))) := by
  intro γ x
  dsimp only
  rw [a.mul, map_mul, deck_act (p := q)]
  rfl

private lemma transition (hq : Reg q ∨ IsHomeomorph q)
    (hp : M.Presents p) (hl : Lifts p q ℓ) {e} (he : e ∉ M.rim) :
    ∃ γ : deck q, ∀ t ∈ Icc (0 : ℝ) 1,
      ℓ e.1 (M.side e t) =
        γ.val (ℓ (M.twin e).1 (M.side (M.twin e) (1 - t))) := by
  rcases hq with h | h
  · exact MeshCosts.transition hp.fits h hl he
  refine ⟨1, fun t ht => h.injective ?_⟩
  exact (hl.eq _ (M.side_mem _ ht)).trans
    ((hp.fits he t ht).trans (hl.eq _ (M.side_mem _ (one_sub_mem ht))).symm)

private lemma Fill.side (h : Fill f g) (M : Mesh A) (e : Edge A) (t : I) :
    g (M.side e t) = chord (f (M.side e 0)) (f (M.side e 1)) t := by
  rw [M.side_zero, M.side_one, M.side_eq, h.line]

private lemma twin (hq : Reg q ∨ IsHomeomorph q)
    (hp : M.Presents p) (hl : Lifts p q ℓ) (hu : Equivariant ρ u) (a : Phase q)
    (v : A → ℂ → X) (hv : ∀ i, Fill (u ∘ ℓ i) (v i)) :
    M.Fits (fun i z => (ρ (a.tag (ℓ i z))).symm (v i z)) := by
  intro e he t ht
  obtain ⟨γ, hg⟩ := transition hq hp hl he
  dsimp only
  rw [hg _ ht, a.mul, map_mul]
  suffices v e.1 (M.side e t) = ρ γ (v (M.twin e).1 (M.side (M.twin e) (1 - t))) by
    rw [this]
    exact congrArg (ρ _).symm ((ρ γ).symm_apply_apply _)
  let r : I := ⟨t, ht⟩
  change v e.1 (M.side e r) = ρ γ (v _ (M.side (M.twin e) (σ r)))
  rw [(hv _).side, (hv _).side, chord_symm, (ρ γ).isometry.map_chord]
  simp only [Function.comp_apply]
  rw [hg _ (by simp), hg _ (by simp), hu, hu, sub_zero, sub_self]

private lemma fills [CompleteSpace X] (hq : Reg q ∨ IsHomeomorph q)
    (hp : M.Presents p) (hl : Lifts p q ℓ) (hu : Equivariant ρ u) :
    ∃ w, Equivariant ρ w ∧ ∀ i, Fill (u ∘ ℓ i) (w ∘ ℓ i) := by
  obtain ⟨a⟩ := phase hq
  choose v hv using fun i => exists_fill (u ∘ ℓ i)
  obtain ⟨b, hb⟩ := hp.desc (twin hq hp hl hu a v hv)
  refine ⟨_, a.equivariant ρ b, fun i => (hv i).congr (fun z hz => ?_)⟩
  have e : q (ℓ i z) = p i z := hl.eq _ hz
  have d : b (p i z) = _ := hb i hz
  simp [e, d]

lemma rebuild [CompleteSpace X] (hq : Reg q ∨ IsHomeomorph q)
    (hp : M.Presents p) (hl : Lifts p q ℓ) (hu : Equivariant ρ u) (n : ℕ) :
    ∃ w, Equivariant ρ w ∧ ∀ i, Rebuilt n (u ∘ ℓ i) (w ∘ ℓ i) := by
  -- As in Presents.refine
  have hr : Lifts (loom p n) q (loom ℓ n) :=
    ⟨fun a => (hl.continuous _).comp a.2.continuous.continuousOn a.2.mapsTo,
      fun a _ hz => hl.eq _ (a.2.mapsTo hz)⟩
  obtain ⟨w, hw, h⟩ := fills hq (hp.refine n) hr hu
  exact ⟨w, hw, fun i p => h (i, p)⟩

lemma raw_bounded (hq : Reg q ∨ IsHomeomorph q)
    {J : Type*} {Y : J → Type*} [∀ j, MetricSpace (Y j)]
    (o : ∀ j, Y j)
    (τ : ∀ j, deck q →* (Y j ≃ᵢ Y j))
    (h : ∀ γ, ∃ C, ∀ j, dist (o j) (τ j γ (o j)) ≤ C) :
    ∃ r : ∀ j, T → Y j, (∀ j, Equivariant (τ j) (r j)) ∧
      ∀ x y, ∃ C, ∀ j, dist (r j x) (r j y) ≤ C := by
  obtain ⟨a⟩ := phase hq
  let r j (x : T) := τ j (a.tag x) (o j)
  have hr j : Equivariant (τ j) (r j) := a.equivariant (τ j) (fun _ => o j)
  have b : ∀ x y, ∃ C, ∀ j, dist (r j x) (r j y) ≤ C := by
    intro x y
    obtain ⟨_, hx⟩ := h (a.tag x)
    obtain ⟨_, hy⟩ := h (a.tag y)
    exact ⟨_, fun j => (dist_triangle_left ..).trans (add_le_add (hx j) (hy j))⟩
  exact ⟨r, hr, b⟩

omit [TopologicalSpace S] in
lemma exists_uniform_raw [Finite A]
    {J : Type*} {Y : J → Type*} [∀ j, MetricSpace (Y j)]
    [∀ j, Space (Y j)] {τ : ∀ j, deck q →* (Y j ≃ᵢ Y j)}
    {r : ∀ j, T → Y j}
    (b : ∀ x y, ∃ C, ∀ j, dist (r j x) (r j y) ≤ C)
    (fill : ∀ j, ∃ v, Equivariant (τ j) v ∧
      ∀ i, Fill (r j ∘ ℓ i) (v ∘ ℓ i)) :
    ∃ (v : ∀ j, T → Y j) (K : ℝ≥0), (∀ j, Equivariant (τ j) (v j)) ∧
      ∀ j, FaceLip K (fun i => v j ∘ ℓ i) := by
  have c : ∀ i, ∃ C : ℝ≥0, ∀ j, (legs (r j ∘ ℓ i)).toNNReal ≤ C := by
    intro i
    obtain ⟨_, hx⟩ := b (ℓ i 1) (ℓ i 0)
    obtain ⟨_, hy⟩ := b (ℓ i Complex.I) (ℓ i 0)
    exact ⟨_, fun j => Real.toNNReal_le_toNNReal (add_le_add (hx j) (hy j))⟩
  choose C hC using c
  obtain ⟨K, hK⟩ := (finite_range C).bddAbove
  choose v hv hf using fill
  exact ⟨v, K, hv, fun j i => (hf j i).lip.weaken ((hC i j).trans (hK (mem_range_self i)))⟩

/-- Uniform existence. This and the next result give fallback
options at indices in a small set. -/
lemma exists_uniform [Finite A] (hq : Reg q ∨ IsHomeomorph q)
    (hp : M.Presents p) (hl : Lifts p q ℓ)
    {J : Type*} {Y : J → Type*} [∀ j, MetricSpace (Y j)]
    [∀ j, Space (Y j)] [∀ j, CompleteSpace (Y j)] (o : ∀ j, Y j)
    (τ : ∀ j, deck q →* (Y j ≃ᵢ Y j))
    (h : ∀ γ, ∃ C, ∀ j, dist (o j) (τ j γ (o j)) ≤ C) :
    ∃ (v : ∀ j, T → Y j) (K : ℝ≥0), (∀ j, Equivariant (τ j) (v j)) ∧
      ∀ j, FaceLip K (fun i => v j ∘ ℓ i) := by
  obtain ⟨r, hr, b⟩ := raw_bounded hq o τ h
  exact exists_uniform_raw b fun j => fills hq hp hl (hr j)

lemma exists_equivariant [Finite A] [CompleteSpace X] [Nonempty X]
    (hq : Reg q ∨ IsHomeomorph q) (hp : M.Presents p) (hl : Lifts p q ℓ)
    (ρ : deck q →* (X ≃ᵢ X)) :
    ∃ (u : T → X) (L : ℝ≥0), Equivariant ρ u ∧ FaceLip L (fun i => u ∘ ℓ i) := by
  obtain ⟨v, K, h, h'⟩ := exists_uniform hq hp hl (Y := fun _ : Unit => X)
    (fun _ => Classical.ofNonempty) (fun _ => ρ) (fun _ => ⟨_, fun _ => le_rfl⟩)
  exact ⟨v (), K, h (), h' ()⟩

end

/-! ## Stopping level

Given target bounds for Lipschitz constant and energy, require
exact samples (from an arbitrary raw field) down to level n; and
impose energy targets with slack decaying to zero. There is a single
choice that meets these goals simultaneously for all feasible n.

This will let us diagonalize pointwise in an ultralimit; no need for
countable incompleteness or other assumptions on the ultrafilter.
-/

open SurfaceMetric

variable {X : Type u} [MetricSpace X]

structure ComponentMesh where
  A : Type
  [finite : Finite A]
  S : Type
  T : Type
  [top : TopologicalSpace T]
  q : T → S
  lift : A → ℂ → T
  reached (x : T) : ∃ (i : A) (γ : deck q), ∃ z ∈ patch, γ.val (lift i z) = x

attribute [instance] ComponentMesh.top ComponentMesh.finite

abbrev FaceBound (P : ComponentMesh) (K : ℝ≥0) (v : P.T → X) :=
  FaceLip K (fun i => v ∘ P.lift i)

lemma lifted (P : TestPiece) (x : P.T) :
    ∃ (i : P.A) (γ : deck P.q), ∃ z ∈ patch, γ.val (P.lift i z) = x := by
  obtain ⟨i, z, hz, e⟩ := P.presents.surj (P.q x)
  obtain ⟨γ, h⟩ := transitive P.regular ((P.lifts.eq i hz).trans e)
  exact ⟨i, γ, z, hz, h⟩

abbrev asFloor (P : TestPiece) : ComponentMesh where
  A := P.A
  S := P.S
  T := P.T
  q := P.q
  lift := P.lift
  reached := lifted P

def Samples (P : ComponentMesh) (u : P.T → X) (n : ℕ) (v : P.T → X) : Prop :=
  ∀ i (p : Panel n), v (P.lift i p.bias) = u (P.lift i p.bias)

structure Trial (P : ComponentMesh) (ρ : deck P.q →* (X ≃ᵢ X)) (K : ℝ≥0) (E : P.A → ℝ)
    (u : P.T → X) (n : ℕ) (v : P.T → X) : Prop where
  equiv : Equivariant ρ v
  bound : FaceBound P K v
  samples : Samples P u n v
  cost : ∀ i, single (v ∘ P.lift i) ≤ E i + MetricMesh.step n

variable {P : ComponentMesh} {ρ : deck P.q →* (X ≃ᵢ X)} {K : ℝ≥0} {E : P.A → ℝ}
  {u v w : P.T → X} {m n : ℕ}

omit [MetricSpace X] in
lemma Samples.of_le (h : Samples P u n v) (e : m ≤ n) : Samples P u m v := by
  induction n, e using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
      refine ih (fun i p => ?_)
      simpa [Panel.bias, Panel.map_child, Chip.put, Chip.shift, corner]
        using h i (p.child (some 0))

lemma Trial.of_le (h : Trial P ρ K E u n v) (e : m ≤ n) : Trial P ρ K E u m v :=
  ⟨h.equiv, h.bound, h.samples.of_le e, fun i =>
    (h.cost i).trans (add_le_add le_rfl (pow_le_pow_of_le_one (by norm_num) (by norm_num) e))⟩

lemma near_bias {z} (hz : z ∈ patch) (n : ℕ) :
    ∃ p : Panel n, p.bias ∈ patch ∧ dist z p.bias ≤ 2 * MetricMesh.step n := by
  obtain ⟨p, h⟩ := Panel.cover n hz
  exact ⟨p, p.mapsTo zero_mem_patch, p.dist_le h ⟨_, zero_mem_patch, rfl⟩⟩

namespace Trial

private lemma diam (h : Trial P ρ K E u n v) (h' : Trial P ρ K E u n w) (x) :
    dist (v x) (w x) ≤ (K + (K : ℝ)) * (2 * MetricMesh.step n) := by
  obtain ⟨i, γ, z, hz, rfl⟩ := P.reached x
  rw [h.equiv, h'.equiv, IsometryEquiv.dist_eq]
  obtain ⟨p, hp, hb⟩ := near_bias hz n
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [add_mul]
  apply (dist_triangle_right _ _ (v (P.lift i p.bias))).trans
  refine add_le_add ((h.bound i).dist_le_mul _ hz _ hp) ?_
  rw [h.samples, ← h'.samples]
  exact (h'.bound i).dist_le_mul _ hz _ hp

variable [Space X]

private lemma closed {a : ℕ → P.T → X}
    (h : ∀ᶠ j in atTop, Trial P ρ K E u n (a j))
    (t : ∀ x, Tendsto (fun j => a j x) atTop (𝓝 (v x))) :
    Trial P ρ K E u n v := by
  have c (i) : FaceConvergence atTop K patch (fun j => a j ∘ P.lift i) (v ∘ P.lift i) :=
    ⟨plate_patch, h.mono (fun _ hj => hj.bound i), fun _ _ _ _ => (t _).dist (t _)⟩
  refine ⟨fun γ x => ?_, fun i => (c i).lip, fun i p => ?_, fun i => ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (t _) (((ρ γ).continuous.tendsto _).comp (t x))
      (h.mono fun _ hj => hj.equiv γ x)
  · exact tendsto_nhds_unique_of_eventuallyEq (t _) tendsto_const_nhds
      (h.mono fun _ hj => hj.samples i p)
  · by_contra! he
    obtain ⟨j, hj, hf⟩ := (h.and ((c i).beat_energy (frame_one _)
      measurableSet_patch Subset.rfl _ he)).exists
    exact hf.not_ge (hj.cost i)

variable [CompleteSpace X]

private lemma all_levels (h : ∀ n, ∃ v, Trial P ρ K E u n v) :
    ∃ v, ∀ n, Trial P ρ K E u n v := by
  choose a ha using h
  have hc (x) : CauchySeq (fun n => a n x) :=
    cauchySeq_of_le_tendsto_0' _ (fun m n e => (ha m).diam ((ha n).of_le e) x)
      (by simpa using (tendsto_step.const_mul 2).const_mul (K + (K : ℝ)))
  choose v t using fun x => cauchySeq_tendsto_of_complete (hc x)
  exact ⟨v, fun n => closed ((eventually_ge_atTop n).mono fun m e => (ha m).of_le e) t⟩

lemma select (P : ComponentMesh) (ρ : deck P.q →* (X ≃ᵢ X)) (K : ℝ≥0)
    (E : P.A → ℝ) (u w : P.T → X) :
    ∃ v, (v = w ∨ Trial P ρ K E u 0 v) ∧
      ∀ n, (∃ y, Trial P ρ K E u n y) → Trial P ρ K E u n v := by
  let s := {n | ∃ y, Trial P ρ K E u n y}
  by_cases h : BddAbove s
  · by_cases ne : s.Nonempty
    · obtain ⟨v, hv⟩ := Nat.sSup_mem ne h
      exact ⟨v, Or.inr (hv.of_le (Nat.zero_le _)),
        fun _ hn => hv.of_le (le_csSup h hn)⟩
    · exact ⟨w, Or.inl rfl, fun n hn => (ne ⟨n, hn⟩).elim⟩
  · have r (n) : n ∈ s := by
      obtain ⟨m, ⟨v, hv⟩, e⟩ := not_bddAbove_iff.mp h n
      exact ⟨v, hv.of_le e.le⟩
    obtain ⟨v, hv⟩ := all_levels r
    exact ⟨v, Or.inr (hv 0), fun n _ => hv n⟩

end Trial

universe u'

/-- Select coherent approvals at all scales. For any fixed level,
eventually the choice is successful to at least that level. -/
lemma approve [Space X]
    {J : Type*} {l : Filter J} {Y : J → Type u'} [∀ j, MetricSpace (Y j)]
    [∀ j, Space (Y j)] [∀ j, CompleteSpace (Y j)] [MeshCosts.Pan.{u'}]
    {τ : ∀ j, deck P.q →* (Y j ≃ᵢ Y j)}
    {r : ∀ j, P.T → Y j}
    (rebuild_r : ∀ j n, ∃ w : P.T → Y j, Equivariant (τ j) w ∧
      ∀ i, Rebuilt n (r j ∘ P.lift i) (w ∘ P.lift i))
    {L : ℝ≥0} {f : P.T → X} (hf : FaceBound P L f)
    (h : ∀ x y, Tendsto (fun j => dist (r j x) (r j y)) l (𝓝 (dist (f x) (f y))))
    (fallback : ∀ j, P.T → Y j) :
    let B j := Trial P (τ j) (L + L + 1) (fun i => single (f ∘ P.lift i)) (r j)
    ∃ v : ∀ j, P.T → Y j, (∀ j, v j = fallback j ∨ B j 0 (v j)) ∧
      ∀ n, ∀ᶠ j in l, B j n (v j) := by
  intro B
  let e i := single (f ∘ P.lift i)
  choose v h₀ h₁ using fun j => Trial.select P (τ j) (L + L + 1) e (r j) (fallback j)
  refine ⟨v, h₀, fun n => ?_⟩
  have d : ∀ᶠ k in atTop, ∀ i, discrete k (f ∘ P.lift i) < e i + MetricMesh.step n :=
    eventually_all.mpr fun i => (tendsto_discrete (hf i)).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ (step_pos n)))
  obtain ⟨k, hd, hk⟩ := (d.and (eventually_ge_atTop n)).exists
  have b : ∀ᶠ j in l, ∀ i, Span (L + L + 1) k (r j ∘ P.lift i) ∧
      discrete k (r j ∘ P.lift i) ≤ e i + MetricMesh.step n := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨t, s⟩ := fixed (hf i) (u := fun j => r j ∘ P.lift i) (fun _ _ => h _ _) k
    exact s.and (t.eventually (ge_mem_nhds (hd i)))
  filter_upwards [b] with j hj
  obtain ⟨w, hw, hb⟩ := rebuild_r j k
  have s : Samples P (r j) k w := fun i p => (hb i p).origin
  have t i := (hb i).sound (hj i).1
  exact h₁ j n ⟨w, hw, fun i => (t i).1, s.of_le hk, fun i => (t i).2.trans (hj i).2⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.Recovery
