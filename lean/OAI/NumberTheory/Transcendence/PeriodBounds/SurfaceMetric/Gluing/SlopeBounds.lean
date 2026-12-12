module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoordinateCharts
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.LipschitzGluing
import Mathlib.Topology.MetricSpace.UniformConvergence


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyGluing

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal UpperHalfPlane Real

universe u

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {X : Type u} [MetricSpace X] {D : Type}
  {f : D → S → X} {A B : Set S}

/-- Uniformly bounded local slopes into a piece of a finite cover.
The bound is in any coordinates, locally uniform *even outside*
the piece: only the endpoint has to be in the piece. Cf.
`SurfaceEnergy/MetricMesh/Piecing` for closely related arguments. -/
def Seam (f : D → S → X) (A : Set S) : Prop :=
  ∀ (c : Tile S) (z : ℂ), z ∈ c.source →
    ∃ K : ℝ≥0, ∀ᶠ w in 𝓝 z, ∀ᶠ v in 𝓝 w, c v ∈ A → ∀ d,
      dist (f d (c w)) (f d (c v)) ≤ K * dist w v

lemma Seam.empty : Seam f ∅ :=
  fun _ _ _ ↦ ⟨0, .of_forall fun _ ↦ .of_forall fun _ ↦ False.elim⟩

lemma Seam.mono (h : Seam f B) (s : A ⊆ B) : Seam f A := by
  intro c z hz
  obtain ⟨K, hK⟩ := h c z hz
  exact ⟨K, hK.mono fun _ hw ↦ hw.mono fun _ hv h ↦ hv (s h)⟩

lemma Seam.union (ha : Seam f A) (hb : Seam f B) : Seam f (A ∪ B) := by
  intro c z hz
  obtain ⟨K, hK⟩ := ha c z hz
  obtain ⟨L, hL⟩ := hb c z hz
  refine ⟨max K L, ?_⟩
  filter_upwards [hK,hL] with w hw hw'
  filter_upwards [hw,hw'] with v hv hv'
  rintro (h|h) d
  · exact (hv h d).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left ..) dist_nonneg)
  · exact (hv' h d).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right ..) dist_nonneg)

lemma Seam.iUnion {ι : Type*} [Finite ι] {P : ι → Set S} (h : ∀ i, Seam f (P i)) :
    Seam f (⋃ i, P i) := by
  classical
  have p (J : Finset ι) : Seam f (⋃ i ∈ J, P i) := by
    induction J using Finset.induction_on with
    | empty => simpa using (Seam.empty (f := f))
    | insert i _ _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (h i).union ih
  let := Fintype.ofFinite ι
  simpa using p Finset.univ

variable [IsSurface S]

lemma Seam.piece {t : Tile S} {s : Set ℂ} (hs : IsCompact s) (ht : s ⊆ t.source)
    {K : ℝ≥0} (h : ∀ d, LipschitzOnWith K (f d ∘ t) s) : Seam f (t '' s) := by
  intro c z hz
  have hc := (hs.image_of_continuousOn (t.continuousOn.mono ht)).isClosed
  have event : ∀ᶠ w in 𝓝 z, ∀ᶠ v in 𝓝 w, c v ∈ t '' s → c w ∈ t '' s := by
    filter_upwards [c.open_source.mem_nhds hz] with w hw
    by_cases hw' : c w ∈ t '' s
    · exact .of_forall fun _ _ ↦ hw'
    filter_upwards [c.continuousAt hw (hc.isOpen_compl.mem_nhds hw')] with v hv
    exact fun h ↦ (hv h).elim
  by_cases hm : c z ∈ t '' s
  · have ht' : c z ∈ t.target := by
      obtain ⟨u, hu, e⟩ := hm
      exact e ▸ t.map_source (ht hu)
    obtain ⟨L, U, hU, hu⟩ := (c.analytic_change t hz ht').contDiffAt.exists_lipschitzOnWith
    refine ⟨K * L, ?_⟩
    filter_upwards [event, eventually_eventually_nhds.mpr hU] with w hw hw'
    filter_upwards [hw, hw'] with v hv hv'
    intro mv d
    have b := hu.dist_le_mul w hw'.self_of_nhds v hv'
    obtain ⟨x, hx, ex⟩ := hv mv
    obtain ⟨y, hy, ey⟩ := mv
    rw [Function.comp_apply, Function.comp_apply, ← ex, ← ey,
        t.left_inv (ht hx), t.left_inv (ht hy)] at b
    rw [← ex, ← ey, NNReal.coe_mul, mul_assoc]
    exact ((h d).dist_le_mul _ hx _ hy).trans
      (mul_le_mul_of_nonneg_left b (by positivity))
  · refine ⟨0, ?_⟩
    filter_upwards [event, c.continuousAt hz (hc.isOpen_compl.mem_nhds hm)] with w hw hw'
    filter_upwards [hw] with v hv
    intro mv
    exact (hw' (hv mv)).elim

lemma on_congr {Y : Type*} [PseudoMetricSpace Y]
    {K : ℝ≥0} {g h : Y → X} {s : Set Y}
    (hl : LipschitzOnWith K g s) (he : EqOn h g s) :
    LipschitzOnWith K h s := by
  intro x hx y hy
  rw [he hx, he hy]
  exact hl hx hy

/-- Coincides with a tile on its domain. -/
def LocalTile (p : ℂ → S) (z : ℂ) : Prop :=
  ∃ t : Tile S, z ∈ t.source ∧ EqOn t p t.source

omit [IsSurface S] in
lemma LocalTile.of_tile (t : Tile S) {z : ℂ} (hz : z ∈ t.source) : LocalTile t z :=
  ⟨t, hz, fun _ _ ↦ rfl⟩

lemma Seam.compact {p : ℂ → S} {s : Set ℂ} (hs : IsCompact s)
    (ht : ∀ z ∈ s, LocalTile p z)
    (h : ∀ z ∈ s, ∃ U ∈ 𝓝[s] z, ∃ K, ∀ d, LipschitzOnWith K (f d ∘ p) U) :
    Seam f (p '' s) := by
  refine hs.induction_on (p := fun V ↦ Seam f (p '' V))
    (by rw [image_empty]; exact .empty)
    (fun _ _ sub hh ↦ hh.mono (image_mono sub))
    (fun _ _ h₁ h₂ ↦ by rw [image_union]; exact h₁.union h₂) ?_
  intro z hz
  obtain ⟨t, htz, he⟩ := ht z hz
  obtain ⟨U, hU, K, hK⟩ := h z hz
  obtain ⟨T, hT, hTU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
  obtain ⟨r, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hT (t.open_source.mem_nhds htz))
  let V := s ∩ closedBall z r
  refine ⟨V, inter_mem_nhdsWithin _ (closedBall_mem_nhds _ hr), ?_⟩
  have htV : V ⊆ t.source := fun _ hv ↦ (sub hv.2).2
  have hUV : V ⊆ U := fun _ hv ↦ hTU ⟨(sub hv.2).1, hv.1⟩
  rw [← (he.mono htV).image_eq]
  exact Seam.piece (hs.inter_right isClosed_closedBall) htV fun d ↦
    on_congr ((hK d).mono hUV) (fun _ hx ↦ congrArg _ (he (htV hx)))

section
omit [IsSurface S]

def EvenLip (f : D → S → X) : Prop :=
  ∀ (t : Tile S) (z : ℂ), z ∈ t.source →
    ∃ U ∈ 𝓝 z, ∃ K, ∀ d, LipschitzOnWith K (f d ∘ t) U

lemma EvenLip.lip (h : EvenLip f) (d : D) : Lip (f d) := by
  intro t z hz
  obtain ⟨U, hU, K, hl⟩ := h t z hz
  exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hl d⟩

lemma Seam.even (h : Seam f univ) : EvenLip f := by
  intro t z hz
  obtain ⟨K, hK⟩ := h t z hz
  obtain ⟨r, hr, hh⟩ := Metric.mem_nhds_iff.mp hK
  refine ⟨_, ball_mem_nhds z hr, K, fun d ↦
    MetricMesh.lipschitzOnWith_of_pointwise (convex_ball z r) fun x hx ↦
      ((hh hx).mono (fun _ h ↦ h trivial d)).filter_mono nhdsWithin_le_nhds⟩

lemma EvenLip.at_tile (h : EvenLip f) {p : ℂ → S} {z : ℂ} (ht : LocalTile p z) :
    ∃ U ∈ 𝓝 z, ∃ K, ∀ d, LipschitzOnWith K (f d ∘ p) U := by
  obtain ⟨t, hz, he⟩ := ht
  obtain ⟨U, hU, K, hl⟩ := h t z hz
  exact ⟨_, inter_mem hU (t.open_source.mem_nhds hz), K, fun d ↦
    on_congr ((hl d).mono inter_subset_left)
      (fun _ hx ↦ congrArg _ (he hx.2).symm)⟩

def EvenHold (f : D → S → X) : Prop :=
  ∀ (t : Tile S) (z : ℂ), z ∈ t.source →
    ∃ U ∈ 𝓝 z, ∃ K α : ℝ≥0, 0 < α ∧ ∀ d, HolderOnWith K α (f d ∘ t) U

lemma EvenHold.hold (h : EvenHold f) (d : D) : Hold (f d) := by
  intro t z hz
  obtain ⟨U, hU, K, α, ha, hl⟩ := h t z hz
  exact ⟨K, α, ha, U, hU, hl d⟩

lemma EvenHold.cover
    (h : ∀ x : S, ∃ (p : ℂ → S) (w : ℂ), p w = x ∧ LocalTile p w ∧
      ∃ U ∈ 𝓝 w, ∃ K α : ℝ≥0, 0 < α ∧ ∀ d, HolderOnWith K α (f d ∘ p) U) :
    EvenHold f := by
  intro t z hz
  obtain ⟨p, w, hw, ⟨c, hc, he⟩, U, hU, K, α, ha, hl⟩ := h (t z)
  have eq := (he hc).trans hw
  have ht : t z ∈ c.target := eq ▸ c.map_source hc
  have ch := t.analytic_change c hz ht
  obtain ⟨L, V, hV, hv⟩ := ch.contDiffAt.exists_lipschitzOnWith
  let g := c.symm ∘ t
  have eqg : g z = w := by
    change c.symm (t z) = _
    rw [← eq, c.left_inv hc]
  let W := V ∩ g ⁻¹' U ∩ t ⁻¹' c.target
  rw [← eqg] at hU
  have hW : W ∈ 𝓝 z :=
    inter_mem (inter_mem hV (ch.continuousAt hU))
      (t.continuousAt hz (c.open_target.mem_nhds ht))
  refine ⟨W, hW, K * L^(α : ℝ), α * 1, by simpa, fun d ↦ ?_⟩
  have hg : HolderOnWith L 1 g W :=
    hv.holderOnWith.mono (fun _ hx ↦ hx.1.1)
  have e : EqOn (f d ∘ t) ((f d ∘ p) ∘ g) W := fun _ hx ↦
    congrArg _ ((c.right_inv hx.2).symm.trans (he (c.map_target hx.2)))
  intro x hx y hy
  rw [e hx, e hy]
  exact ((hl d).comp hg (fun _ hx ↦ hx.1.2)) x hx y hy

end

open scoped UniformConvergence in
lemma EvenHold.bounded [CompactSpace S] [ConnectedSpace S] (h : EvenHold f) :
    ∃ M, ∀ d x y, dist (f d x) (f d y) ≤ M := by
  let g : S → D →ᵤ X := fun x ↦ UniformFun.ofFun (fun d ↦ f d x)
  have hg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨t, ht, rfl⟩ := Tile.exists_center x
    obtain ⟨U, hU, K, α, ha, hl⟩ := h t 0 ht
    have hh : HolderOnWith K α (g ∘ t) U := fun _ hx _ hy ↦
      UniformFun.edist_le.mpr fun d ↦ hl d _ hx _ hy
    rw [ContinuousAt, ← t.map_nhds_eq ht, tendsto_map'_iff]
    exact (hh.continuousOn ha).continuousAt hU
  have hc : Continuous (fun p : S × S ↦ edist (g p.1) (g p.2)) := by fun_prop
  obtain ⟨⟨x,y⟩, _, hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  have hw : IsClopen (g ⁻¹' eball (g y) ⊤) :=
    IsClopen.preimage ⟨isClosed_eball_top, isOpen_eball⟩ hg
  have hn : edist (g x) (g y) < ⊤ := by
    change x ∈ g ⁻¹' eball (g y) ⊤
    rw [hw.eq_univ ⟨y, by simp⟩]
    trivial
  refine ⟨(edist (g x) (g y)).toReal, fun d x' y' ↦ ?_⟩
  rw [dist_edist]
  exact ENNReal.toReal_mono hn.ne (UniformFun.edist_le.mp (hm (mem_univ (x', y'))) d)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyGluing
