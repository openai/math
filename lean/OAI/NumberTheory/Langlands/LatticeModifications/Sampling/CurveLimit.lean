module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Perturb
public import OAI.AlgebraicGeometry.Langlands.Berk.CurvePSH
import OAI.NumberTheory.Langlands.BLine.Limits

/-! Closure in curve charts. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands

open Set Filter Topology Berk
open scoped Berk

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A]
  {S : Set (Berk A)}

theorem compactCriterion_curve (hs : IsOpen S) (hc : ∀ x ∈ S, Covered K x) :
    CompactCriterion (fun v : (A →ₐ[K] K) → ℝ => WPSHOn S (-v)) := by
  rintro v hv ⟨M,hvb,approx⟩ x hx
  obtain ⟨c,hx'⟩ := hc x hx
  refine ⟨c,hx',BLine.wpshOn_of_approx (c.e.isOpen_inter_preimage hs) ?_ ?_ M ?_
    _ ⟨c.e.map_target hx',by simpa [c.e.right_inv hx']⟩⟩
  · intro y _
    exact ⟨M,Eventually.of_forall fun z => by simpa using hvb (c.point z)⟩
  · intro z hz
    exact (hv.neg _).comp (c.continuousAt_point hz.1)
  intro C hC hu g hg hg' z hz a ha V hV
  have pc : ContinuousOn c.point C :=
    fun _ hy => (c.continuousAt_point (hu hy).1).continuousWithinAt

  have bcont : ContinuousOn (fun t => -g (c.coord t)) (c.point '' C) := by
    refine ContinuousOn.neg (ContinuousOn.comp hg (f := c.coord) ?_ ?_)
    · rintro _ ⟨y,hy,rfl⟩
      exact (c.continuousAt_coord (c.point_mem (hu hy).1)).continuousWithinAt
    · rintro _ ⟨y,hy,rfl⟩
      rw [c.coord_point (hu hy).1]; exact hy
  obtain ⟨w,hw,hwb,hwz,hwc⟩ := approx (c.point z) (-a) (lt_neg.mp ha)
    _ (hC.image_of_continuousOn pc) _ bcont.upperSemicontinuousOn (by
      rintro _ ⟨y,hy,rfl⟩
      rw [c.coord_point (hu hy).1]
      exact neg_lt.mp (hg' y hy))
  refine ⟨(-w) ∘ c.point, ?_, ?_, ?_, z, mem_of_mem_nhds hV, lt_neg.mpr hwz⟩
  · intro y hy
    exact (c.wpsh_iff hy.1).mp (hw _ hy.2)
  · exact fun y _ => (neg_le_abs _).trans (hwb _)
  intro y hy
  apply neg_lt.mpr
  simpa only [c.coord_point (hu hy).1] using hwc _ ⟨y,hy,rfl⟩


/-- Closure with fixed uniform error at fixed tags (no arc perturbation).
`w` are superharmonic approximants to the net with (eventual)
uniform error bound `ε`. Assume the net converges continuously at
each classical point, or more generally `close`. Return some
superharmonic function within the *same* error bound.
-/
theorem fixedError_curve (hs : IsOpen S) (hc : ∀ x ∈ S, Covered K x)
    {ι : Type*} (F : Filter ι) [F.NeBot] (v : (A →ₐ[K] K) → ℝ)
    (w : ι → (A →ₐ[K] K) → ℝ) (M ε : ℝ)
    (hw : ∀ᶠ i in F, WPSHOn S (-w i))
    (hb : ∀ᶠ i in F, ∀ x, |w i x| ≤ M)
    (close : ∀ x, ∀ δ > ε, ∀ᶠ p in F ×ˢ 𝓝 x, |v x - w p.1 p.2| ≤ δ) :
    ∃ u, WPSHOn S (-u) ∧ ∀ x, |v x - u x| ≤ ε := by
  let f (p : ι × (A →ₐ[K] K)) := -w p.1 p.2
  have up (x) : (F ×ˢ 𝓝 x).IsBoundedUnder (· ≤ ·) f :=
    isBoundedUnder_of_eventually_le ((tendsto_fst.eventually hb).mono
      fun _ hp => (neg_le_abs _).trans (hp _))
  have lo (x) : (F ×ˢ 𝓝 x).IsCoboundedUnder (· ≤ ·) f := by
    exact isCoboundedUnder_le_of_eventually_le _ ((tendsto_fst.eventually hb).mono
      fun _ hp => neg_le_neg ((le_abs_self _).trans (hp _)))
  let g x := limsup f (F ×ˢ 𝓝 x)
  refine ⟨-g,?_,?_⟩

  · rw [neg_neg]
    intro x hx
    obtain ⟨c,hx'⟩ := hc x hx
    refine ⟨c,hx', BLine.wpshAt_of_limsup (w := fun i => (-w i) ∘ c.point) (F := F)
      ((c.e.isOpen_inter_preimage hs).mem_nhds
        ⟨c.e.map_target hx',by simpa [c.e.right_inv hx']⟩) ?_ ⟨M,?_⟩ ?_ ?_⟩
    · exact hw.mono fun i hi y hy => (c.wpsh_iff hy.1).mp (hi _ hy.2)
    · filter_upwards [tendsto_fst.eventually hb] with p hp
      simpa using hp (c.point p.2)
    · intro z hz a ha
      exact (tendsto_id.prodMap (c.continuousAt_point hz.1)).eventually
        (eventually_lt_of_limsup_lt ha (up _))
    · intro z hz a ha bad
      have tend := c.continuousAt_coord (c.point_mem hz.1)
      rw [ContinuousAt,c.coord_point hz.1] at tend
      refine frequently_lt_of_lt_limsup (lo _) ha ?_
      filter_upwards [(tendsto_id.prodMap tend).eventually bad,
        tendsto_snd.eventually (continuous_pt.continuousAt.eventually
          (c.e.open_target.eventually_mem (c.point_mem hz.1)))] with p hp hp'
      simpa [c.point_coord hp'] using hp
  · intro x
    apply le_of_forall_gt_imp_ge_of_dense
    intro δ hδ
    have hi : g x ≤ δ - v x :=
      limsup_le_of_le (lo _) ((close x δ hδ).mono fun p hp => by unfold f; grind)
    have hf : -δ - v x ≤ g x :=
      le_limsup_of_frequently_le ((close x δ hδ).mono fun p hp => by unfold f; grind).frequently (up _)
    simp; grind


/-- Approximate weak superharmonicity. -/
def AW (S : Set (Berk A)) (ε : ℝ) (u : (A →ₐ[K] K) → ℝ) : Prop :=
  ∃ v, WPSHOn S (-v) ∧ ∀ x, |u x - v x| ≤ ε

theorem AW.limit {ι : Type*} (F : Filter ι) [F.NeBot]
    (hs : IsOpen S) (hc : ∀ x ∈ S, Covered K x)
    {u : ι → (A →ₐ[K] K) → ℝ} {v : (A →ₐ[K] K) → ℝ} {M ε : ℝ}
    (hu : ∀ᶠ i in F, AW S ε (u i))
    (hb : ∀ᶠ i in F, ∀ x, |u i x| ≤ M)
    (hv : ∀ x, Tendsto (Function.uncurry u) (F ×ˢ 𝓝 x) (𝓝 (v x))) :
    AW S ε v := by
  unfold AW at hu
  obtain ⟨w, hw⟩ := Filter.skolem.mp hu
  refine fixedError_curve hs hc F v w (M+ε) ε (hw.mono fun _ h => h.1) ?_ ?_
  · exact (hw.and hb).mono fun i h x => by
      have := h.1.2 x
      have := h.2 x
      grind
  intro x δ hδ
  filter_upwards [tendsto_fst.eventually hw, (hv x).eventually
    (Metric.ball_mem_nhds _ (sub_pos.mpr hδ))] with p hp hp'
  simp only [Function.uncurry, Real.dist_eq] at hp'
  have := hp.2 p.2
  grind


variable {I X : Type*} {Y : I → Type*} {U : UFrame I}
  {D : Drift U X Y} {f : (A →ₐ[K] K) → X} {u : ∀ i, Y i → ℝ}
  {c : (A →ₐ[K] K) → ℝ} {m : ℝ}

theorem Drift.Perturbs.curve (hs : IsOpen S) (cov : ∀ x ∈ S, Covered K x)
    (hp : D.Perturbs f u c (fun w => WPSHOn S (-w)) m)
    (hf : D.Stable f) (hc : Continuous c) (M : ℝ) :
    WPSHOn S (fun t => -clip M (D.low u (f t) - ↑(c t))) := by
  have cn (a : ℝ) : WPSHOn S (K := K) (fun _ => a) := by
    intro x hx
    obtain ⟨e,he⟩ := cov x hx
    exact ⟨e,he,BLine.wpshAt_const a⟩
  refine hp.transfer hf hc (compactCriterion_curve hs cov) (fun a => cn (-a)) ?_ M
  intro w hw a
  change WPSHOn S (fun t => -min a (w t))
  simp_rw [show ∀ x y : ℝ, -min x y = max (-x) (-y) by grind]
  exact (cn _).max hw

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
