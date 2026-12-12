module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.SmoothMetrics
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.DifferentialData
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.LocalTiling
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ReferenceGeometry
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PlaneOperators


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff

variable {S T ι : Type} [TopologicalSpace S] [TopologicalSpace T]
variable {c : Coordinates S} {U : Set S} {π : T → S} {H : S → T → Op}

private lemma iterLim {V : Set ℂ} (o : IsOpen V)
    {z : ℂ} {F : ℂ → Op} (hf : ContDiffWithinAt ℝ ∞ F V z) (n : ℕ) :
    ∃ y, Tendsto (iteratedFDeriv ℝ n F) (𝓝[V] z) (𝓝 y) := by
  obtain ⟨u,hu,p,hp⟩ := hf n le_top
  obtain ⟨B,bo,bz,bu⟩ := mem_nhdsWithin.mp hu
  have sub : B ∩ V ⊆ u := (inter_subset_inter_right _ (subset_insert ..)).trans bu
  have so := bo.inter o
  have sn : B ∩ V ∈ 𝓝[V] z := inter_mem (nhdsWithin_le_nhds (bo.mem_nhds bz)) self_mem_nhdsWithin
  have cp := hp.cont n le_rfl z (bu ⟨bz, Or.inl rfl⟩)
  refine ⟨_, (cp.mono_of_mem_nhdsWithin (mem_of_superset sn sub)).tendsto.congr' ?_⟩
  filter_upwards [sn] with w hw
  exact ((hp.mono sub).eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl so.uniqueDiffOn hw).trans
    (iteratedFDerivWithin_of_isOpen _ so hw)

private lemma Ambient.profile {G : S → ℂ → Op} (h : Ambient c U G)
    (cut : Cutting c U) (piece : Piece U π) :
    Profile c U π (fun a => G a ∘ c.read a ∘ π) where
  pos a t := h.pos a _
  compat t := h.compat _
  continuous a := (h.smooth a).continuousOn.comp
    ((c.continuous a).comp piece.continuous.continuousOn (mapsTo_preimage ..))
    (fun _ ht => mem_image_of_mem _ ht)
  smooth a := by
    have sub : c.view a U ⊆ c.read a '' c.src a := image_mono inter_subset_left
    refine ⟨G a, (h.smooth a).mono sub, (fun _ _ => rfl), fun n => ?_⟩
    let D := π ⁻¹' U
    let f := iteratedFDeriv ℝ n (G a) ∘ c.read a ∘ π
    have lim (t) (ht : π t ∈ c.src a) : ∃ L, Tendsto f (𝓝[D] t) (𝓝 L) := by
      have ca := (c.continuousAt ht).comp piece.continuous.continuousAt
      have m : Tendsto (c.read a ∘ π) (𝓝[D] t) (𝓝[c.view a U] ((c.read a ∘ π) t)) :=
        tendsto_nhdsWithin_iff.mpr ⟨ca.continuousWithinAt, by
          filter_upwards [eventually_mem_nhdsWithin,
            nhdsWithin_le_nhds (piece.continuous.continuousAt ((c.source a).mem_nhds ht))]
            with y hy ha using ⟨π y, ⟨ha,hy⟩, rfl⟩⟩
      obtain ⟨L,hL⟩ := iterLim (cut.view a)
        ((h.smooth a _ (mem_image_of_mem _ ht)).mono sub) n
      exact ⟨L,hL.comp m⟩
    refine ⟨extendFrom D f, continuousOn_extendFrom (fun t _ => piece.dense t) lim, ?_⟩
    intro t ht
    exact tendsto_nhds_unique
      (tendsto_pure_nhds f t)
      ((tendsto_extendFrom (lim t ht.1)).mono_left (pure_le_nhdsWithin ht.2))

private lemma Profile.finer {V} (h : V ⊆ U) {T' : Type} [TopologicalSpace T'] {f : T' → T}
    (hf : Continuous f) (metric : Profile c U π H) :
    Profile c V (π ∘ f) (fun a => H a ∘ f) where
  continuous a := (metric.continuous a).comp hf.continuousOn (fun _ ht => ht)
  smooth a := by
    obtain ⟨F, smooth, eq, deriv⟩ := metric.smooth a
    refine ⟨F, smooth.mono (image_mono (inter_subset_inter_right _ h)),
      fun _ ht => eq ⟨ht.1,h ht.2⟩, fun n => ?_⟩
    obtain ⟨L,cont,eqL⟩ := deriv n
    exact ⟨L ∘ f, cont.comp hf.continuousOn (fun _ ht => ht),
      fun _ ht => eqL ⟨ht.1,h ht.2⟩⟩
  pos a t := metric.pos a (f t)
  compat t a b ht := metric.compat (f t) a b (h ht)

private lemma faa (D : Set ℂ)
    (P : ℂ → FormalMultilinearSeries ℝ ℂ ℂ) (Q : ℂ → FormalMultilinearSeries ℝ ℂ Op)
    (hP : ∀ n, ContinuousOn (fun z => P z n) D)
    (hQ : ∀ n, ContinuousOn (fun z => Q z n) D)
    (n : ℕ) : ContinuousOn (fun z => (Q z).taylorComp (P z) n) D :=
  continuousOn_finsetSum _ fun c _ =>
    (c.compAlongOrderedFinpartitionL ℝ ℂ ℂ Op).continuous_uncurry_of_multilinear.comp_continuousOn
      ((hQ _).prodMk (continuousOn_pi.mpr fun i => hP (c.partSize i)))

private lemma coeff (cut : Cutting c U) (metric : Profile c U π H)
    {p : ℂ → T} {a : S} {D : Set ℂ} (cv : Convex ℝ D) (ne : (interior D).Nonempty)
    (cl : IsClosed D)
    (cp : ContinuousOn p D) (mp : MapsTo p D (π ⁻¹' c.src a))
    (mi : MapsTo p (interior D) (π ⁻¹' U))
    (sp : ContDiffOn ℝ ∞ (c.read a ∘ π ∘ p) D) :
    ContDiffOn ℝ ∞ (H a ∘ p) D := by
  have ud := uniqueDiffOn_convex cv ne
  have di := (cv.closure_interior_eq_closure_of_nonempty_interior ne).trans cl.closure_eq
  let f := c.read a ∘ π ∘ p
  obtain ⟨F, sF, eqF, jet⟩ := metric.smooth a
  have m : MapsTo p (interior D) (π ⁻¹' (c.src a ∩ U)) :=
    fun _ hw => ⟨mp (interior_subset hw), mi hw⟩
  have mf : MapsTo f (interior D) (c.view a U) := fun _ hw => ⟨_,m hw,rfl⟩
  have eq : EqOn (F ∘ f) (H a ∘ p) (interior D) := fun _ hw => eqF (m hw)
  rw [contDiff_closed_iff cv di ud]
  refine ⟨(metric.continuous a).comp cp mp,
    (sF.comp (sp.mono interior_subset) mf).congr eq.symm, fun n => ?_⟩
  have le (i : ℕ) : (i : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  choose Q cQ eqQ using jet
  refine ⟨_, faa D (ftaylorSeriesWithin ℝ f D) (fun z i => Q i (p z))
    (fun i => sp.continuousOn_iteratedFDerivWithin (le i) ud)
    (fun i => (cQ i).comp cp mp) n, fun z hz => ?_⟩
  have fd : ContDiffAt ℝ ∞ f z := sp.contDiffAt (mem_interior_iff_mem_nhds.mp hz)
  have s := sF.contDiffAt ((cut.view a).mem_nhds (mf hz))
  have pz : ftaylorSeriesWithin ℝ f D z = ftaylorSeries ℝ f z :=
    funext fun i => iteratedFDerivWithin_eq_iteratedFDeriv ud (fd.of_le (le i)) (interior_subset hz)
  have qz : ftaylorSeries ℝ F (f z) = (fun i => Q i (p z)) := funext fun i => eqQ i (m hz)
  simp only [pz, ← qz, ← iteratedFDeriv_comp s fd (le n)]
  exact ((eq.eventuallyEq_of_mem (isOpen_interior.mem_nhds hz)).iteratedFDeriv ℝ n).eq_of_nhds

namespace SmoothTri

variable {M : Mesh ι} {p : ι → ℂ → T}
variable (tri : SmoothTri c U π M p) (piece : Piece U π)
variable (cut : Cutting c U) (metric : Profile c U π H)
variable {i : ι} {z : ℂ} {a b : S}

include tri

lemma interior_core (hz : z ∈ interior patch) : π (p i z) ∈ U := by
  by_contra h
  obtain ⟨e, -, s, hs, e⟩ := (tri.border _).mp h
  have eq := tri.presents.eq_of_mem_interior hz (M.side_mem _ hs) e.symm
  exact M.side_notMem_interior _ _ (eq.2 ▸ hz)

include piece

private lemma near (hz : z ∈ patch) (ha : π (p i z) ∈ c.src a) :
    ∀ᶠ w in 𝓝[patch] z, π (p i w) ∈ c.src a :=
  (tri.presents.continuous i z hz) (piece.continuous.continuousAt ((c.source a).mem_nhds ha))

include cut metric

open Metric in
private lemma coeff_patch (hz : z ∈ patch) (ha : π (p i z) ∈ c.src a) :
    ContDiffWithinAt ℝ ∞ (H a ∘ p i) patch z := by
  obtain ⟨ε, εpos, m⟩ := Metric.mem_nhdsWithin_iff.mp (tri.near piece hz ha)
  obtain ⟨r,rpos,lt⟩ := exists_between εpos
  let D := closedBall z r ∩ patch
  have sub : D ⊆ patch := inter_subset_right
  have nb : D ∈ 𝓝[patch] z :=
    inter_mem (nhdsWithin_le_nhds (closedBall_mem_nhds _ rpos)) self_mem_nhdsWithin
  have ne : (interior D).Nonempty := by
    rw [interior_inter, interior_closedBall _ rpos.ne']
    exact mem_closure_iff_nhds.mp (closure_interior_patch.symm ▸ hz) _ (ball_mem_nhds _ rpos)
  have mp : MapsTo (p i) D (π ⁻¹' (c.src a)) :=
    fun _ hw => m ⟨closedBall_subset_ball lt hw.1, hw.2⟩
  have s := coeff cut metric ((convex_closedBall ..).inter convex_patch) ne
    (isClosed_closedBall.inter isClosed_patch) ((tri.presents.continuous i).mono sub) mp
    (fun _ hw => tri.interior_core (interior_mono sub hw))
    (fun w hw => (tri.smooth i a w hw.2 (mp hw)).1.mono sub)
  exact (s z ⟨mem_closedBall_self rpos.le,hz⟩).mono_of_mem_nhdsWithin nb

-- cf. PeriodBounds.SurfaceEnergy.MetricVelocity.PositiveCoframes for star trick. Riemannian in the spec repeats
-- Op.SPD there to keep the spec cone separate.

private def pull (c : Coordinates S) (π : T → S) (H : S → T → Op) (p : ℂ → T)
    (a : S) (z : ℂ) : Op :=
  let A := fderivWithin ℝ (c.read a ∘ π ∘ p) patch z
  A.adjoint * H a (p z) * A

omit piece cut in
private lemma pos (hz : z ∈ patch) (ha : π (p i z) ∈ c.src a) :
    Riemannian (pull c π H (p i) a z) := by
  obtain ⟨sym, pos⟩ := metric.pos a _ ha
  rw [← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at sym
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (sym.conjugate' _), fun v hv => ?_⟩
  change 0 < quad (_ * _ * _) _
  rw [quad_comp]
  apply pos
  have inj := Op.det_ne_zero_iff_injective.mp
    (right_ne_zero_of_mul (tri.smooth i a _ hz ha).2.ne')
  exact fun e => hv (inj (e.trans (map_zero _).symm))

private lemma smooth_pull (hz : z ∈ patch) (ha : π (p i z) ∈ c.src a) :
    ContDiffWithinAt ℝ ∞ (pull c π H (p i) a) patch z := by
  have s := (tri.smooth i a _ hz ha).1.fderivWithin_right (m := ∞)
    uniqueDiffOn_patch (by simp) hz
  exact (((starL' ℝ : Op ≃L[ℝ] Op).contDiff.contDiffAt.comp_contDiffWithinAt z s).mul
    (tri.coeff_patch piece cut metric hz ha)).mul s

omit cut in
private lemma pull_eq_core (hi : z ∈ interior patch) (ha : π (p i z) ∈ c.src a)
    (hb : π (p i z) ∈ c.src b) :
    pull c π H (p i) a z = pull c π H (p i) b z := by
  have hz := interior_subset hi
  obtain ⟨f,eq,df,fquad⟩ := metric.compat _ a b (tri.interior_core hi) ha hb
  have tend := (piece.continuous.comp_continuousOn (tri.presents.continuous i)) z hz
  have chain := df.hasFDerivAt.comp_hasFDerivWithinAt z
    ((tri.smooth i a _ hz ha).1.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have db := (chain.congr_of_eventuallyEq (eq.comp_tendsto tend) eq.eq_of_nhds).fderivWithin
    (uniqueDiffOn_patch z hz)
  refine Op.ext (tri.pos metric hz ha).1 (tri.pos metric hz hb).1 fun v => ?_
  simp only [pull, quad_comp]
  rw [db]
  exact fquad _

private lemma pull_eq (hz : z ∈ patch) (ha : π (p i z) ∈ c.src a)
    (hb : π (p i z) ∈ c.src b) :
    pull c π H (p i) a z = pull c π H (p i) b z := by
  have : (𝓝[interior patch] z).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_interior_patch])
  apply tendsto_nhds_unique_of_eventuallyEq
    ((tri.smooth_pull piece cut metric hz ha).continuousWithinAt.mono interior_subset)
    ((tri.smooth_pull piece cut metric hz hb).continuousWithinAt.mono interior_subset)
  filter_upwards [eventually_mem_nhdsWithin,
    (nhdsWithin_mono z interior_subset) (tri.near piece hz ha),
    (nhdsWithin_mono z interior_subset) (tri.near piece hz hb)]
    with w hw h k using tri.pull_eq_core piece metric hw h k

private lemma realize (PF : MetricVelocity.Foundations.{0,0}) :
    ∃ g : Cloth ι, Cloth.Smooth g ∧ Reflects c π H p g := by
  let G i (w : ℂ) := pull c π H (p i) (π (p i w)) w
  have tensor (i) : MetricVelocity.Tensor (G i) patch := by
    refine ⟨fun z hz => ?_, fun z hz => tri.pos metric hz (c.center _)⟩
    have ha := c.center (π (p i z))
    refine (tri.smooth_pull piece cut metric hz ha).congr_of_eventuallyEq_of_mem ?_ hz
    filter_upwards [eventually_mem_nhdsWithin, tri.near piece hz ha]
      with w hw h using tri.pull_eq piece cut metric hw (c.center _) h
  choose g frame eq using fun i => (PF.coframe _ _).mp (tensor i)
  refine ⟨g, ⟨fun i => (frame i).smooth, fun i => (frame i).pos⟩, fun i a z hz ha v => ?_⟩
  rw [← PF.gram, ← eq i z hz]
  unfold G
  rw [tri.pull_eq piece cut metric hz (c.center _) ha]
  exact quad_comp ..

end SmoothTri

theorem Profiles.of_prerequisites (pf : MetricVelocity.Foundations.{0,0}) : Profiles where
  rules cut piece :=
    { ambient := fun h => h.profile cut piece
      finer := by
        intro V h T' inst π' f hf eq H m
        subst π'
        exact m.finer h hf
      realize := fun tri _ metric => tri.realize piece cut metric pf }
  naked ι := ⟨fun _ => (pf.standard _).smooth, fun _ => (pf.standard _).pos⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
