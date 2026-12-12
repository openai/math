module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.RadialCutoff
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.BallEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.BondDomination
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCovers
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SmoothMetric

/-!
# Radial interpolation

This file isolates the metric estimates for interpolating to a constant
in a distant band, using a contraction to a point. We can then transport
compactified approximations, not necessarily equivariant themselves,
with explicit radial formula. Will use for chords in a CAT(0) target
and for pointwise chords in a continuous mapping space.
Cf. `MeshCosts.Fuse` (`fuse_lip`) for Lipschitz-on-set version of
the variable-time chord bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped UpperHalfPlane ENNReal ContDiff Manifold

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped unitInterval

variable {S U : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
    {p : U → S} {g : ConformalMetric S}
    {X : Type*} [MetricSpace X]

section

variable [PreconnectedSpace S]

lemma wick_dist (a : S) (n : ℕ) (x z : S) :
    dist (wick g a n x) (wick g a n z) ≤ g.d x z := by
  let := g.metricSpace
  refine ((LipschitzWith.projIcc _).dist_le_mul ..).trans ?_
  rw [dist_sub_right, NNReal.coe_one, one_mul, Real.dist_eq]
  rw [g.d_comm a x, g.d_comm a z]; exact abs_dist_sub_le x z a

omit [ChartedSpace ℂ U] [IsSurface U] in
/-- Span bound uniform in n. Triangle estimate as in MeshCosts.Fuse,
directly at local-distance level. -/
lemma wick_span (hp : Continuous p)
    (y : X) (θ : X → I → X)
    (hs : ∀ x x' t, dist (θ x t) (θ x' t) ≤ dist x x')
    (ht : ∀ x t u, dist (θ x t) (θ x u) ≤ dist x y * dist t u)
    (f : U → X) (d b : Depth S) (hf : d.Span g p f)
    (hb : ∀ x, dist (f x) y ≤ b.bound g (p x)) :
    ∃ D : Depth S, ∀ a n, D.Span g p (fun x => θ (f x) (wick g a n (p x))) := by
  obtain ⟨D,hD⟩ := d.exists_add b g
  refine ⟨D, fun a n x => ConformalMetric.BondDomination.mono ?_ (hD _)⟩
  intro R hR
  obtain ⟨L,hL,hL'⟩ := exists_between (show d.bound g (p x) < R - b.bound g (p x) from lt_sub_iff_add_lt.mpr hR)
  filter_upwards [hf x L hL, (continuous_snd.tendsto (x,x)).eventually
    ((((b.continuous_bound g).comp hp).tendsto x).eventually
      (gt_mem_nhds (show b.bound g (p x) < R - L from lt_sub_comm.mp hL')))]
      with z h k
  refine (dist_triangle _ (θ (f z.2) (wick g a n (p z.1))) _).trans ?_
  calc
    _ ≤ L * g.d (p z.1) (p z.2) + ((R - L) * g.d (p z.1) (p z.2)) :=
      add_le_add ((hs ..).trans h) ((ht ..).trans
        ((mul_le_mul_of_nonneg_left (wick_dist ..) dist_nonneg).trans
          (mul_le_mul_of_nonneg_right ((hb _).trans k.le) (g.d_nonneg ..))))
    _ = _ := by ring

end

/-- If the pullback by a local isomorphism is locally Lipschitz and
the field is constant near each missing point, it's locally
Lipschitz. (Compare CoverCosts.GlassProof Lip.descend, surjective
case; here use BondDomination characterization.) -/
private lemma lip_closes {F : S → X} (y : X) (hp : Hol p) (he : IsLocalHomeomorph p)
    (hl : Lip (F ∘ p)) (h : ∀ z ∉ range p, ∀ᶠ w in 𝓝 z, F w = y) : Lip F := by
  obtain ⟨g⟩ := nonempty_gown S
  rw [lip_iff_lipAt g]
  intro z
  by_cases hz : z ∈ range p
  · obtain ⟨x,rfl⟩ := hz
    obtain ⟨K,hK⟩ := (lip_iff_tension g hp he).mp hl x
    exact ⟨K, ConformalMetric.tension_id.mp ((ConformalMetric.tension_pre_iff (he.map_nhds_eq x)).mp hK)⟩
  · exact ⟨0, ConformalMetric.tension_id.mp ((g.tension_const id y z).congr .rfl
      (EventuallyEq.symm (h z hz)))⟩

/-- Approximation using any contraction onto a point. -/
theorem Roof.spray [Hull] [Lub]
    (hc : Coast g p) (r : Roof p) (f : U → X) (a : S)
    (y : X) (θ : X → I → X)
    (hs : ∀ x x' t, dist (θ x t) (θ x' t) ≤ dist x x')
    (ht : ∀ x t u, dist (θ x t) (θ x u) ≤ dist x y * dist t u)
    (h0 : ∀ x, θ x 0 = x)
    (h1 : ∀ x, θ x 1 = y)
    (hf : ∃ d : Depth S, d.Span g p f)
    (hb : ∃ b : Depth S, ∀ x, dist (f x) y ≤ b.bound g (p x))
    (hfac : Function.FactorsThrough f r.q) :
    ∃ F, r.Approx g f F ∧
      (∀ n x, F n (r.cap.ι (r.q x)) = θ (f x) (wick g a n (p x))) ∧
      (∀ n z, z ∉ range r.cap.ι → ∀ᶠ w in 𝓝 z, F n w = y) := by
  obtain ⟨d,hf⟩ := hf
  obtain ⟨b,hb⟩ := hb
  have := hc.reg.base_connected
  obtain ⟨D,hD⟩ := wick_span hc.reg.cover.continuous y θ hs ht f d b hf hb
  let i := r.cap.ι ∘ r.q
  let v (n : ℕ) (x : U) := θ (f x) (wick g a n (p x))
  let F n := Function.extend i (v n) (fun _ => y)
  have he n : F n ∘ i = v n := by
    funext x
    refine Function.FactorsThrough.extend_apply (f := i) (g := v n) ?_ (fun _ => y) x
    intro x' z hx
    have e : r.q x' = r.q z := r.cap.embed.injective hx
    unfold v
    rw [hfac e, ← r.comm, ← r.comm, e]
  have stop n z (hz : z ∉ range i) : ∀ᶠ w in 𝓝 z, F n w = y := by
    borelize S
    have k := (Lub.sound hc).proper a ((n : ℝ) + 1)
    have k' := (Hull.proper_cover r.b_reg.cover r.b_finite).isCompact_preimage k
    have hzr : z ∉ range r.cap.ι := by
      rwa [show range r.cap.ι = range i by simp [i, range_comp, r.q_reg.surj.range_eq]]
    filter_upwards [((k'.image r.cap.embed.continuous).isClosed.isOpen_compl.mem_nhds
      (fun hz => hzr (image_subset_range _ _ hz)))] with w hw
    by_cases hh : w ∈ range i
    · obtain ⟨x,rfl⟩ := hh
      have h : (n : ℝ) + 1 < g.d a (p x) := by
        rw [← r.comm]
        exact lt_of_not_ge fun h => hw ⟨_, h, rfl⟩
      rw [show F n (i x) = _ from congrFun (he n) x]
      unfold v wick
      rw [projIcc_of_right_le _ (show 1 ≤ g.d a (p x) - n by linarith)]
      exact h1 _
    · exact Function.extend_apply' _ _ _ hh
  refine ⟨F, ⟨?_, ⟨D,fun n => he n ▸ hD a n⟩, ?_⟩, fun n x => congrFun (he n) x,
    fun n z hz => stop n z fun ⟨x,e⟩ => hz ⟨_,e⟩⟩
  · intro n
    refine lip_closes y (p := i) (r.cap.hol.comp r.q_hol)
      (r.cap.embed.isLocalHomeomorph.comp r.q_reg.cover.isLocalHomeomorph)
      ?_ (stop n)
    rw [he n, lip_iff_tension g hc.hol hc.reg.cover.isLocalHomeomorph]
    exact fun x => ⟨_,hD a n x⟩
  · intro K hK
    let := g.metricSpace
    obtain ⟨R,hR⟩ := (hK.image (continuous_const.dist continuous_id :
      Continuous (g.d a))).bddAbove
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)]
      with n hn
    intro x hx
    change F n (i x) = _
    rw [show F n (i x) = _ from congrFun (he n) x]
    unfold v wick
    have h : g.d a (p x) ≤ n := (hR (mem_image_of_mem _ hx)).trans hn
    rw [projIcc_of_le_left _ (sub_nonpos.mpr h)]
    exact h0 _

omit [IsSurface U] in
/-- Distance to a constant point has polynomial growth for fields
descending to the finite cover. Bound by the sup over a fiber,
itself with the same Span.
(For the sup estimate cf. OAI.NumberTheory.Transcendence.PeriodRelations.Equisingularity.Interpolate `sup_lip`;
similar calculation here with the given distance bound.) -/
theorem Roof.gap (r : Roof p) (hp : Reg p) {f : U → X} {d : Depth S}
    (hf : d.Span g p f) (hfac : Function.FactorsThrough f r.q) (y : X) :
    ∃ b : Depth S, ∀ x, dist (f x) y ≤ b.bound g (p x) := by
  have := hp.base_connected
  let v (x : U) (γ : deck p) := dist (f (γ.val x)) y
  let h (x : U) := ⨆ γ, v x γ
  have hb x : BddAbove (range (v x)) := by
    let F := Function.extend r.q f (fun _ => y)
    refine ((r.b_finite (p x)).image (fun z => dist (F z) y)).bddAbove.mono ?_
    rintro _ ⟨γ, rfl⟩
    exact ⟨r.q (γ.val x), (r.comm _).trans (γ.property x),
      congrArg (dist · y) (hfac.extend_apply _ _)⟩
  have hv (γ) : d.Span g p (fun x => v x γ) := by
    have hz : d.Span g p (f ∘ γ.val) := by
      intro x
      have hh := (hf (γ.val x)).pre γ.val.continuous.continuousAt
      rwa [γ.property, show p ∘ γ.val = p from funext γ.property] at hh
    exact hz.nonexp (F := (dist · y)) (fun a b => abs_dist_sub_le _ _ _)
  have hs : d.Span g p h := by
    rw [Depth.span_iff hp.cover.isLocalHomeomorph]
    intro x z K hK
    have hk γ := abs_sub_le_iff.mp ((hv γ).le hK)
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨sub_le_iff_le_add.mpr (ciSup_le fun γ =>
      (sub_le_iff_le_add.mp (hk γ).1).trans (by gcongr; exact le_ciSup (hb z) γ)),
      sub_le_iff_le_add.mpr (ciSup_le fun γ =>
      (sub_le_iff_le_add.mp (hk γ).2).trans (by gcongr; exact le_ciSup (hb x) γ))⟩
  obtain ⟨b,k⟩ := hs.growth_deck hp fun γ x =>
    (Equiv.mulRight γ).iSup_comp (g := v x)
  exact ⟨b, fun x => (le_ciSup (hb x) 1).trans (k _)⟩

/-- Cf. CoverCosts `LiftConstruction.yard` (compact) and `Yard.descend`. -/
theorem Roof.factors [Hoist] (r : Roof p) (hp : Reg p)
    {ρ : deck p →* (X ≃ᵢ X)} (hk : r.ψ.ker ≤ ρ.ker)
    {f : U → X} (hf : Equivariant ρ f) : Function.FactorsThrough f r.q := by
  intro x z h
  obtain ⟨γ,hγ,rfl⟩ := (Hoist.q_iff hp r x z).mp h
  rw [hf, show ρ γ = 1 from hk hγ]
  rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
