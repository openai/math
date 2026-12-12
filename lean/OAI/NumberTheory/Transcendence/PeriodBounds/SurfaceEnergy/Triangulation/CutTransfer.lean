module

import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.SeamTransitions
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.CutCalibration
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.MetricPullback
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.CutSplitting
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.BoundaryRegularity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Transferring through cuts

*Arithmetic estimates* §C7 (6518), smooth triangulation.

Uses in particular MetricMesh.Selvedge (and bump trick as there).
Overlap and pass via Stretch (compare MetricVelocity.TransferProof.twist,
HemProof for similar rechart setups).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff

variable {S T T' : Type} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace T']
variable {ι κ : Type}

variable {π : T → S} {π' : T' → S} {U V : Set S} {t : T}

section
variable [T2Space S]

private lemma Piece.opening (h : Piece U π) (op : IsOpen U) (ht : π t ∈ U) :
    𝓝 (π t) ≤ map π (𝓝 t) := by
  refine le_trans ?_ (map_mono (h.splitOver.core_nhds ht))
  rw [map_comap, h.range_eq]
  exact le_inf le_rfl (le_principal_iff.mpr (mem_of_superset (op.mem_nhds ht) subset_closure))

theorem Pieces.of_prerequisites : Pieces where
  info op _ h :=
    { range := h.range_eq
      core := by
        refine .of_continuous_injective_isOpenMap (h.continuous.comp continuous_subtype_val)
          (fun x y e => Subtype.ext ((h.unique _ y.2).unique e rfl)) ?_
        rw [isOpenMap_iff_nhds_le]
        intro x
        rw [domRestrict_eq, ← map_map,
          (op.preimage h.continuous).isOpenEmbedding_subtypeVal.map_nhds_eq]
        exact h.opening op x.property
      branches := h.branches
      unique := fun p => by
        obtain ⟨f,e⟩ := h.equiv p
        exact ⟨f,f.continuous,funext e⟩
      projects := fun s _ _ _ p => by
        have := h.hausdorff
        obtain ⟨f,c,e⟩ := h.project p s
        refine ⟨f, ⟨c,funext e⟩, fun g hg => ?_⟩
        exact hg.continuous.ext_on p.dense c
          fun t ht => (h.unique _ (s ht)).unique (congrFun hg.eq t) (e t) }

end
private lemma modelize {g : ℂ → ℂ} {z : ℂ} (hz : z ∈ patch)
    (sm : ∀ᶠ w in 𝓝[patch] z, ContDiffWithinAt ℝ ∞ g patch w) :
    ∃ f, g =ᶠ[𝓝[patch] z] f ∧ ContDiffAt ℝ ∞ f z ∧ fderiv ℝ f z = fderivWithin ℝ g patch z := by
  obtain ⟨r,rpos,h⟩ := Metric.mem_nhdsWithin_iff.mp sm
  obtain ⟨s,spos,lt⟩ := exists_between rpos
  obtain ⟨u,upos,us⟩ := exists_between spos
  let b : ContDiffBump z := ⟨u,s,upos,us⟩
  have cut : ContDiffOn ℝ ∞ (fun w => b w • g w) patch := by
    intro w hw
    by_cases hw' : w ∈ Metric.ball z r
    · exact b.contDiff.contDiffWithinAt.smul (h ⟨hw',hw⟩)
    · have hn : w ∉ tsupport b := by
        rw [b.tsupport_eq]
        exact fun m => hw' (Metric.closedBall_subset_ball lt m)
      refine (contDiffWithinAt_const (c := (0:ℂ))).congr_of_eventuallyEq_of_mem ?_ hw
      filter_upwards [nhdsWithin_le_nhds (notMem_tsupport_iff_eventuallyEq.mp hn)]
        with x hx
      rw [show b x = 0 from hx, zero_smul]
  obtain ⟨f,d,c⟩ := MetricMesh.extend_patch cut
  have e : g =ᶠ[𝓝[patch] z] f := by
    filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds b.eventuallyEq_one] with w hw hw'
    simp only [c hw, show b w = 1 from hw', one_smul]
  refine ⟨f,e,d.contDiffAt, ?_⟩
  exact (((d.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq e
    (e.self_of_nhdsWithin hz)).fderivWithin (uniqueDiffOn_patch z hz)).symm
variable {c : Coordinates S}

private lemma finer [T2Space S] (piece : Piece U π)
    (s : V ⊆ U) (cut : Cutting c V) (fine : Piece V π')
    {f} (proj : Projects π π' f)
    [Finite ι] {M : Mesh ι} {p} (hp : SmoothTri c V π' M p) :
    Stripe c V π M.neg (fun i => f ∘ p i) := by
  have := fine.hausdorff
  have eq (x) : π (f x) = π' x := congrFun proj.eq x
  have inj : InjOn f (π' ⁻¹' V) := by
    intro x hx y hy h
    exact (fine.unique _ hy).unique (by rw [← eq, ← eq, h]) rfl
  have ci i := proj.continuous.comp_continuousOn (hp.presents.continuous i)
  have core (i) {z} (hz : z ∈ interior patch) : π' (p i z) ∈ V :=
    hp.interior_core hz
  refine ⟨fun i => ⟨ci i, ?_, ?_⟩, ?_, fun i z hz => ?_, ?_⟩
  · have op : IsOpenEmbedding ((interior patch).domRestrict (p i)) :=
      (hp.presents.chart i).isOpenEmbedding_restrict
    refine .of_continuous_injective_isOpenMap (proj.continuous.comp op.continuous)
      (fun x y h => op.injective (inj (core i x.property) (core i y.property) h)) ?_
    intro u hu
    let b := (interior patch).domRestrict (p i)
    have open_img : IsOpen ((π' ∘ b) '' u) := by
      apply isOpen_iff_mem_nhds.mpr
      rintro _ ⟨x,hx,rfl⟩
      apply fine.opening cut.open_U (core i x.property)
      change _ ∈ map π' (𝓝 (b x))
      rw [← op.map_nhds_eq x, map_map]
      exact image_mem_map (hu.mem_nhds hx)
    convert open_img.preimage piece.continuous using 1
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,(eq _).symm⟩
    · rintro ⟨x,hx,e⟩
      exact ⟨x,hx,(piece.unique _ (s (core i x.property))).unique (eq _) e.symm⟩
  · intro z hz
    let a := π (f (p i z))
    have ha : π' (p i z) ∈ c.src a := eq _ ▸ c.center a
    obtain ⟨g,near,d,dg⟩ := modelize (g := c.read a ∘ π' ∘ p i) hz (by
      filter_upwards [hp.presents.continuous i z hz
        (fine.continuous.continuousAt ((c.source a).mem_nhds ha)), eventually_mem_nhdsWithin]
        with w haw hw using (hp.smooth i a w hw haw).1)
    refine ⟨g, ?_, d, dg.symm ▸ (hp.smooth i a z hz ha).2⟩
    filter_upwards [near] with w hw
    exact (congrArg (c.read a) (eq _)).trans hw
  · intro i j ne
    rw [Function.onFun, disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,h⟩
    exact ne (hp.presents.eq_of_mem_interior hz (interior_subset hw)
      (inj (core _ hz) (core _ hw) h.symm)).1
  · show π (f _) ∈ V
    rw [eq]
    exact core i hz
  · intro x hx
    obtain ⟨t,rfl⟩ := (fine.unique x hx).exists
    obtain ⟨i,z,hz,rfl⟩ := hp.presents.surj t
    exact mem_iUnion.mpr ⟨i,z,hz,eq _⟩

private lemma single [T2Space S] (piece : Piece U π)
    (dense : U ⊆ closure V) [Finite ι] {n : ι → Bool} {p}
    (hp : Stripe c V π n p) : Dissection (c.observe π) n p := by
  have := piece.hausdorff
  let B := ⋃ i, p i '' patch
  have compact : IsCompact B := isCompact_iUnion fun i =>
    isCompact_patch.image_of_continuousOn (hp.plot i).continuous
  have cover : V ⊆ π '' B := by
    unfold B
    rw [image_iUnion]
    simp_rw [image_image]
    exact hp.cover
  have sub : π ⁻¹' U ⊆ B := by
    intro t ht
    obtain ⟨y, hy, e⟩ := closure_minimal cover (compact.image piece.continuous).isClosed (dense ht)
    exact (piece.unique _ ht).unique e rfl ▸ hy
  exact ⟨hp.plot, hp.disjoint, fun t =>
    mem_iUnion.mp (closure_minimal sub compact.isClosed (piece.dense t))⟩

private lemma relayInfo [T2Space S] (cut : Cutting c U) (piece : Piece U π) :
    RelayInfo c U π where
  tri hp := single piece subset_closure (finer piece Subset.rfl cut piece
    (f := id) ⟨continuous_id, rfl⟩ hp)
  finer s h _ _ _ h' _ proj _ _ _ _ hp := finer piece s h h' proj hp
  finer_metric proj := by
    intro ι p H g r
    rw [← proj.eq] at r
    exact r
  single d := single piece d
  combine sep dense ι _ n p hp := by
    refine single piece dense ⟨fun i => (hp i.1).plot i.2, ?_,
      fun i _ hz => mem_iUnion.mpr ⟨_,(hp i.1).core i.2 hz⟩, ?_⟩
    · rintro ⟨a,i⟩ ⟨b,j⟩ ne
      by_cases e : a = b
      · subst b
        exact (hp a).disjoint (fun h => ne (congrArg _ h))
      · rw [Function.onFun, disjoint_left]
        rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,h⟩
        exact disjoint_left.mp (sep e) ((hp a).core i hz) (h ▸ (hp b).core j hw)
    · exact iUnion_subset fun a => (hp a).cover.trans (iUnion_subset fun i =>
        fun _ hx => mem_iUnion.mpr ⟨⟨a,i⟩,hx⟩)

private lemma compareGram {p q} {H} {m} {g : Cloth ι} {h : Cloth κ}
    (rp : Reflects c π H p g) (rq : Reflects c π H q h)
    {i j} (hq : Plot (c.observe π) m (q j))
    {z} {f : ℂ → ℂ} (hz : z ∈ interior patch) (hw : f z ∈ interior patch)
    (e : p i =ᶠ[𝓝 z] q j ∘ f) (df : DifferentiableAt ℝ f z) (v : ℂ) :
    ‖g i z v‖ ^ 2 = ‖h j (f z) (fderiv ℝ f z v)‖ ^ 2 := by
  let a := π (q j (f z))
  have eq : p i z = q j (f z) := e.eq_of_nhds
  have ha : π (p i z) ∈ c.src a := eq.symm ▸ c.center a
  obtain ⟨_,near,d,-⟩ := hq.model _ (interior_subset hw)
  have dn := mem_interior_iff_mem_nhds.mp hw
  rw [nhdsWithin_eq_nhds.mpr dn] at near
  have dq : DifferentiableAt ℝ (c.read a ∘ π ∘ q j) (f z) :=
    (d.differentiableAt (by simp)).congr_of_eventuallyEq near
  have chain := ((dq.hasFDerivAt.comp z df.hasFDerivAt).congr_of_eventuallyEq
    (e.fun_comp (c.read a ∘ π))).fderiv
  rw [rp i a z (interior_subset hz) ha, rq j a _ (interior_subset hw) (c.center a),
    fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz),
    fderivWithin_of_mem_nhds dn, eq]
  rw [show fderiv ℝ (c.read a ∘ π ∘ p i) z = _ from chain]
  rfl

universe u

theorem CutCalibration.of_prerequisites : CutCalibration.{u} where
  info := relayInfo
  overlap := by
    intro T _ _ r _ _ _ _ hp hq z w hz hw e
    have s := (Stretches.of_prerequisites.{0}).info T
    have t := s.same univ r
    obtain ⟨_,a⟩ := s.rechart t t (fun _ : Unit => hp) (fun _ : Unit => hq)
      (fun _ _ _ => mem_univ _)
    have turn := (a () ()).turns
    let f := (plotSel hp).rotate (plotSel hq)
    obtain ⟨src,fw⟩ := ((s.rotate (plotSel hp) (plotSel hq)).2.2 _ hz _ hw).mp e
    have n := f.open_source.mem_nhds src
    have d := turn.smooth.contDiffAt n
    exact ⟨f,fw,(s.rotate_eq _ _).eventuallyEq_of_mem n,d,
      d.differentiableAt (by simp),turn.pos _ src⟩
  pass := by
    intro T _ _ _ _ _ _ r _ _ _ _ hp hq
    have s := (Stretches.of_prerequisites.{0}).info T
    have t := s.same univ r
    obtain ⟨_,a⟩ := s.rechart t t hp.plot hq.plot (fun _ _ _ => mem_univ _)
    obtain ⟨D,o,m,-⟩ := s.diff (s.canvas hp) (s.canvas hq) a
    exact ⟨D,o,m⟩
  gramAt rp rq _ _ _ hq _ _ hz hw e df v :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (compareGram rp rq hq hz hw e df v).symm
  gram rp rq _ hq D e i j z hz :=
    compareGram rp rq (hq.plot j) ((D.source i).sub _ hz) ((D.target j).sub _ ((D.e i j).map_source hz))
      ((e i j).eventuallyEq_of_mem ((D.e i j).open_source.mem_nhds hz))
      ((D.diff _ _ hz).differentiableAt (by simp))
  lip hp hq _ _ := hp.lip hq

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
