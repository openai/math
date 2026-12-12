module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.DirichletDensity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Stability
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.EnergyLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.ScalarCosts

/-!
# Sampling a metric differential

Varying conformal surfaces with holes and varying tiles near one point
of metric differentiation. We keep fixed the sample locations in
tile coordinates. The plane quotient extending beyond the tile
is available as in the manuscript; use FlatCostComparison to compare fees,
without passing to a subsequence to fix tile directions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

universe u

/-- A crop around x at scale r, possibly with an extra sign. -/
def Crop (B : Set ℂ) (x : ℂ) (r : ℝ) (p : ℂ → ℂ) : Prop :=
  ∃ t : ℂ, t ∈ B ∧ ∃ σ : ℝ, |σ| = 1 ∧
    ∀ z, p z = x + r • σ • (z - t)

section
variable {X : Type u} [MetricSpace X] {f : ℂ → X} {x : ℂ}
variable {d : Type} [Fintype d] {ℓ : ℂ →L[ℝ] EuclideanSpace ℝ d}
variable {B : Set ℂ} {K : Type} {r : K → ℝ} {p : K → ℂ → ℂ} {l : Filter K}

theorem crop_limit (h : HasMDAt f (fun v => ‖ℓ v‖) x)
    (hB : IsCompact B) (hp : ∀ k, Crop B x (r k) (p k))
    (hr : Tendsto r l (𝓝[>] 0))
    (y z : ℂ) :
    Tendsto (fun k => dist (f (p k y)) (f (p k z)) / r k) l
      (𝓝 (dist (ℓ y) (ℓ z))) := by
  let pairs (u : ℂ × ℝ) := (u.2 • (y - u.1), u.2 • (z - u.1))
  let D := pairs '' (B ×ˢ sphere 0 1)
  have hD : IsCompact D :=
    (hB.prod (isCompact_sphere ..)).image (by unfold pairs; fun_prop)
  have H : Tendsto (fun p : ℝ × ℂ × ℂ =>
      dist (f (x + p.1 • p.2.1)) (f (x + p.1 • p.2.2)) / p.1)
      ((𝓝[>] (0:ℝ)) ×ˢ 𝓝ˢ D) (𝓝 (dist (ℓ y) (ℓ z))) := by
    rw [hD.prod_nhdsSet_eq_biSup]
    refine tendsto_iSup.mpr fun u => tendsto_iSup.mpr fun hu => ?_
    obtain ⟨⟨t, σ⟩, ⟨-, hσ⟩, rfl⟩ := hu
    have ha : ‖σ‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hσ
    have he : ‖ℓ (σ • (y - t) - σ • (z - t))‖ = dist (ℓ y) (ℓ z) := by
      rw [← smul_sub, sub_sub_sub_cancel_right, map_smul, norm_smul, ha, one_mul, map_sub, dist_eq_norm]
    rw [← he]
    exact h ..
  choose t ht σ hσ e using hp
  have hpairs : Tendsto (fun k => pairs (t k, σ k)) l (𝓝ˢ D) := by
    refine Tendsto.mono_right ?_ principal_le_nhdsSet
    exact tendsto_principal.mpr (Eventually.of_forall fun k =>
      mem_image_of_mem _ ⟨ht k, by simpa using hσ k⟩)
  simp_rw [e]
  exact H.comp (hr.prodMk hpairs)

variable [WSpace X] [Space X] [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]

/-- Sample in a shrinking crop. After scaling, one can instead sample
the linearization, taking scalar fees. -/
theorem crop_compare [FlatCostComparison.{0,u}] [Spring.{u,u}]
    (h : HasMDAt f (fun v => ‖ℓ v‖) x)
    (onto : Function.Surjective ℓ)
    (hB : IsCompact B) (hp : ∀ k, Crop B x (r k) (p k))
    (pos : ∀ k, 0 < r k) (lim : Tendsto r l (𝓝 0))
    {T : K → Type} [∀ k, TopologicalSpace (T k)] [∀ k, ChartedSpace ℂ (T k)]
    [∀ k, IsSurface (T k)] [∀ k, CompactSpace (T k)]
    {ι : Type} [Finite ι] {Q : ∀ k, ι → Port (T k)}
    (hQ : ∀ k, Legal (Q k))
    {w : ℝ} (hw : ∀ k i, Width (Q k) i w)
    (z : ι → ℂ) :
    Tendsto (fun k => fee (Q k) (f ∘ p k ∘ z) / r k ^ 2 -
      ∑ j, fee (Q k) (fun i => ℓ (z i) j)) l (𝓝 0) := by
  have hr := tendsto_nhdsWithin_iff.mpr ⟨lim, Eventually.of_forall pos⟩
  have : ∀ k, Fact (0 < (r k)⁻¹) := fun k => ⟨inv_pos.mpr (pos k)⟩
  let F (k) : ℂ → Zoom (r k)⁻¹ X := Zoom.mk ∘ f ∘ p k
  have conv (a b : ℂ) :
      Tendsto (fun k => dist (F k a) (F k b)) l (𝓝 (dist (ℓ a) (ℓ b))) :=
    (crop_limit h hB hp hr a b).congr fun _ => div_eq_inv_mul ..
  choose e he using onto
  have : ∀ k, PureSpace (Zoom (r k)⁻¹ X) := fun k =>
    Spring.pure Zoom.wMap_val (pos k) fun _ _ =>
      (mul_inv_cancel_left₀ (pos k).ne' _).symm
  refine (FlatCostComparison.compare hQ hw (f := fun k => F k ∘ e) ?_
    (a := fun k => F k ∘ z) (b := ℓ ∘ z) ?_).congr ?_
  · intro a b
    simpa only [Function.comp_apply, he] using conv (e a) (e b)
  · intro i
    simpa only [Function.comp_apply, he, dist_self] using conv (z i) (e (ℓ (z i)))
  · intro k
    change fee (Q k) (@Zoom.mk (r k)⁻¹ _ ∘ (f ∘ p k ∘ z)) - _ = _
    rw [Spring.scale Zoom.wMap_mk (r := (r k)⁻¹) (fun _ _ => rfl) (hQ k),
      inv_pow, ← div_eq_inv_mul]
    rfl

end

/-! ## Integrated estimate -/

section

variable {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
variable {ι : Type} [Finite ι]

/-- The two tariffs (actual target and scalar one) use the same
surface with holes, with controlled collars. -/
def Matched (w : ℝ) (t : (ι → X) → ℝ) (s : (ι → ℝ) → ℝ) : Prop :=
  ∃ (T : Type) (_ : TopologicalSpace T) (_ : ChartedSpace ℂ T)
    (_ : IsSurface T) (_ : CompactSpace T) (P : ι → Port T),
    Legal P ∧ (∀ i, Width P i w) ∧ t = fee P ∧ s = fee P

variable {B : Set ℂ} {f : ℂ → X} {z : ι → ℂ}
variable {w : ℝ}

/-- Uniform bound; use with X in any universe but faces of diameter at most two. -/
private theorem Matched.bound [Charge.{u}]
    {t : (ι → X) → ℝ} {s : (ι → ℝ) → ℝ} (m : Matched w t s) (hw : 0 < w)
    (dia : ∀ a ∈ B, ∀ b ∈ B, dist a b ≤ 2)
    {x : ℂ} (hx : x ∈ B)
    {p : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hp : Crop B x r p) (into : MapsTo p B B)
    (hz : ∀ i, z i ∈ B)
    {L : ℝ≥0} (lip : LipschitzOnWith L f B) :
    |t (f ∘ p ∘ z) / r ^ 2| ≤ 2 * Real.pi / w * Nat.card ι * (2 * (L:ℝ)) ^ 2 := by
  obtain ⟨T, _, _, _, _, P, hP, hwidth, rfl, -⟩ := m
  have := Fintype.ofFinite ι
  have pp := Charge.for_fee hP X
  have near (a : ℂ) (ha : a ∈ B) (b : ℂ) (hb : b ∈ B) :
      dist (f (p a)) (f (p b)) ≤ 2 * L * r := by
    refine (lip.dist_le_mul _ (into ha) _ (into hb)).trans ?_
    obtain ⟨u, _, σ, hσ, eq⟩ := hp
    rw [eq, eq, dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hr,
      dist_smul₀, Real.norm_eq_abs, hσ, one_mul, dist_sub_right,
      mul_comm 2, mul_assoc, mul_comm 2]
    gcongr
    exact dia _ ha _ hb
  rw [abs_div, abs_of_pos (sq_pos_of_pos hr), div_le_iff₀ (sq_pos_of_pos hr)]
  rw [← sub_zero (fee P _), ← pp.const (f (p x))]
  refine (pp.lip hwidth
    (fun i j => near _ (hz i) _ (hz j)) (fun _ _ => near _ hx _ hx)).trans ?_
  rw [tsum_fintype]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => near _ (hz i) _ hx) (by positivity)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  exact le_of_eq (by ring)

variable [FlatCostComparison.{0,u}] [Spring.{u,u}]

private theorem twin_limit
    {r : ℕ → ℝ} (pos : ∀ n, 0 < r n) (lim : Tendsto r atTop (𝓝 0))
    (hB : IsCompact B)
    {x : ℂ} {p : ℕ → ℂ → ℂ} (hp : ∀ n, Crop B x (r n) (p n))
    {d : Type} [Fintype d] {ℓ : ℂ →L[ℝ] EuclideanSpace ℝ d}
    (h : HasMDAt f (fun v => ‖ℓ v‖) x) (onto : Function.Surjective ℓ)
    {t : ℕ → (ι → X) → ℝ} {s : ℕ → (ι → ℝ) → ℝ} (hm : ∀ n, Matched w (t n) (s n))
    (z : ι → ℂ) :
    Tendsto (fun n => t n (f ∘ p n ∘ z) / r n ^ 2 -
      ∑ j, s n (fun i => ℓ (z i) j)) atTop (𝓝 0) := by
  choose T top chart surf cmp Q legal width et es using hm
  simp_rw [et, es]
  exact crop_compare h onto hB hp pos lim legal width z

/-- Integrated approximation when scalar evaluations approximate the
density on crops of a.e. linearization. All rates in n (outer tile
size going to zero) can be nonuniform. -/
theorem loupe [Charge.{u}]
    (hw : 0 < w) (hB : IsCompact B)
    (dia : ∀ a ∈ B, ∀ b ∈ B, dist a b ≤ 2)
    (mass : 0 < volume.real B)
    {L : ℝ≥0} (lip : LipschitzOnWith L f B)
    (hz : ∀ i, z i ∈ B)
    {r : ℕ → ℝ} (pos : ∀ n, 0 < r n) (lim : Tendsto r atTop (𝓝 0))
    {p : ℕ → ℂ → ℂ → ℂ}
    (hp : ∀ x ∈ B, ∀ n, Crop B x (r n) (p n x))
    (into : ∀ x ∈ B, ∀ n, MapsTo (p n x) B B)
    {t : ℕ → ℂ → (ι → X) → ℝ} {s : ℕ → ℂ → (ι → ℝ) → ℝ}
    (hm : ∀ x ∈ B, ∀ n, Matched w (t n x) (s n x))
    {G : ℕ → ℂ → ℝ} (hG : ∀ n, IntegrableOn (G n) B)
    (e : ∀ᵐ x ∂volume.restrict B, ∀ n, G n x = t n x (f ∘ p n x ∘ z) / r n ^ 2)
    {q : ℂ → ℝ} (hq : IntegrableOn q B)
    {ε : ℝ} (hε : 0 < ε)
    (scalar : ∀ᵐ x ∂volume.restrict B,
      ∃ (d : Type) (_ : Fintype d) (ℓ : ℂ →L[ℝ] EuclideanSpace ℝ d),
      HasMDAt f (fun v => ‖ℓ v‖) x ∧ Function.Surjective ℓ ∧
      ∀ᶠ n in atTop, |(∑ j, s n x (fun i => ℓ (z i) j)) - q x| ≤ ε) :
    ∀ᶠ n in atTop,
      |(∫ x in B, G n x) - ∫ x in B, q x| < 2 * ε * volume.real B := by
  let E (n : ℕ) (x) := max ε |G n x - q x|
  have tend : ∀ᵐ x ∂volume.restrict B,
      Tendsto (fun n => E n x) atTop (𝓝 ε) := by
    filter_upwards [ae_restrict_mem hB.measurableSet, e, scalar] with x hx eq md
    obtain ⟨d, _, ℓ, h, onto, small⟩ := md
    have conv := twin_limit pos lim hB (hp x hx) h onto (hm x hx) z
    simp_rw [← eq] at conv
    have upper := conv.abs.add_const ε
    rw [abs_zero, zero_add] at upper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
      (Eventually.of_forall fun _ => le_max_left ..) ?_
    filter_upwards [small] with n hn
    exact max_le (le_add_of_nonneg_left (abs_nonneg _))
      ((abs_sub_le ..).trans (add_le_add le_rfl hn))

  have int_const (c : ℝ) : Integrable (fun _ => c) (volume.restrict B) :=
    integrableOn_const hB.measure_lt_top.ne
  have gap (n) : Integrable (fun x => |G n x - q x|) (volume.restrict B) :=
    ((hG n).integrable.sub hq.integrable).abs
  have ei (n) : Integrable (E n) (volume.restrict B) := (int_const ε).sup (gap n)
  let A := 2 * Real.pi / w * Nat.card ι * (2 * (L:ℝ)) ^ 2
  have bd : Integrable (fun x => max ε (A + |q x|)) (volume.restrict B) :=
    (int_const ε).sup ((int_const A).add hq.integrable.abs)
  have bd' (n) : ∀ᵐ x ∂volume.restrict B, ‖E n x‖ ≤ max ε (A + |q x|) := by
    filter_upwards [ae_restrict_mem hB.measurableSet, e] with x hx eq
    rw [Real.norm_of_nonneg (show 0 ≤ E n x from hε.le.trans (le_max_left ..))]
    refine max_le_max le_rfl ((abs_sub ..).trans (add_le_add ?_ le_rfl))
    rw [eq]
    exact (hm x hx n).bound hw dia hx (pos n) (hp x hx n) (into x hx n) hz lip
  have D := tendsto_integral_of_dominated_convergence _
    (fun n => (ei n).aestronglyMeasurable) bd bd' (f := fun _ => ε) tend
  rw [setIntegral_const, smul_eq_mul, mul_comm] at D
  have lt : ε * volume.real B < 2 * ε * volume.real B :=
    mul_lt_mul_of_pos_right (by linarith only [hε]) mass
  filter_upwards [D.eventually (gt_mem_nhds lt)] with n hn
  rw [← integral_sub (hG n).integrable hq.integrable]
  exact abs_integral_le_integral_abs.trans_lt
    ((integral_mono (gap n) (ei n) (fun _ => le_max_right ..)).trans_lt hn)

end

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
