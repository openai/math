module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.ParameterMatching
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Metric

/-!
# Vertices and triangulation theorem

*Arithmetic estimates* §C7 (6518), smooth triangulation.

Moved out of Crown.
The compact mesh quotient maps to the piece. Over core-minus-marks
this is 1-to-1; that part is dense upstairs and normal downstairs in
the traces-of-neighborhoods sense, so by the Split criterion the
whole map is 1-to-1.

Uses MetricMesh.DigitTailLaws (compact mesh quotient).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff

/-- Abstract application of the split criterion + uniqueness. -/
lemma Whole.crown
    {X Y : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {V : Set X} (w : Whole V) {p : Y → X} (ct : Continuous p)
    (dense : Dense (p ⁻¹' V))
    (one : ∀ x ∈ V, ∃! y, p y = x)
    (finite : ∀ x, (p ⁻¹' {x}).Finite) :
    Function.Injective p := by
  have tag : Tagged V id := w.tagged continuous_id
  have s : SplitOver V p := by
    refine ⟨⟨ct,dense,?_⟩,inferInstance,inferInstance,one,finite⟩
    intro N y o h
    obtain ⟨C,_,u⟩ := tag.exists_tag o h
    exact ⟨C,h,ct.continuousAt.eventually u⟩
  have piece := s.piece
  obtain ⟨g,cg,e⟩ := piece.lift w continuous_id (mapsTo_id _)
  exact Function.LeftInverse.injective (g := g)
    (piece.rigid (cg.comp ct) (fun y => e (p y)))

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
  [T2Space S] {c : Coordinates S} {U : Set S} {π : T → S} {A : Set T}

/-- Punctured neighborhoods also at marked interior points. -/
lemma Piece.minus_marks (h : Piece U π) (k : Cutting c U) (fin : A.Finite) :
    Whole ((π ⁻¹' U) \ A) := by
  have := h.hausdorff
  let V := π ⁻¹' U
  let D := V \ A
  suffices ok : ∀ (x : T) (N : Set T), N ∈ 𝓝 x →
      ∃ B ∈ 𝓝[D] x, B ⊆ N ∩ D ∧ IsConnected B by
    constructor
    · intro x
      refine mem_closure_iff_nhds.mpr fun N n => ?_
      obtain ⟨B,_,s,d⟩ := ok x N n
      exact d.nonempty.mono s
    · intro x N n
      obtain ⟨B,m,s,d⟩ := ok x N n
      exact ⟨B,m,s,d.isPreconnected⟩
  intro x N n
  have avoid : (A \ {x})ᶜ ∈ 𝓝 x := fin.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  let W := N ∩ (A \ {x})ᶜ
  have wn : W ∈ 𝓝 x := inter_mem n avoid
  have sub (y) (yw : y ∈ W) (yv : y ∈ V) (ny : y ∉ A ∨ y ≠ x) : y ∈ N ∩ D :=
    ⟨yw.1, yv, ny.elim id fun ne a => yw.2 ⟨a,ne⟩⟩
  by_cases hx : x ∈ V ∩ A
  case neg =>
    obtain ⟨B,m,s,d⟩ := h.normal x W wn
    have nb := mem_closure_iff_nhdsWithin_neBot.mp (h.dense x)
    refine ⟨_, nhdsWithin_mono x sdiff_subset m, fun y hy =>
      sub y (s hy).1 (s hy).2 (or_iff_not_imp_left.mpr ?_), nonempty_of_mem m, d⟩
    rintro a rfl
    exact hx ⟨(s hy).2, not_not.mp a⟩
  let a := π x
  let R := c.read a ∘ π
  let Src := π ⁻¹' c.src a
  have vs : V ∩ Src ∈ 𝓝 x :=
    h.continuous.continuousAt (inter_mem (k.open_U.mem_nhds hx.1)
      ((c.source a).mem_nhds (c.center _)))
  have mapR : map R (𝓝 x) = 𝓝 (R x) := h.map_nhds k hx.1 (c.center _)
  obtain ⟨E,m,s,d⟩ := punctured_neighborhood (show R '' (W ∩ (V ∩ Src)) ∈ 𝓝 (R x) by
    rw [← mapR]; exact image_mem_map (inter_mem wn vs))
  have see : E ⊆ c.view a U := by
    intro z hz
    obtain ⟨y,⟨_,v,u⟩,rfl⟩ := (s hz).1
    exact ⟨_,⟨u,v⟩,rfl⟩
  refine ⟨π ⁻¹' (c.write a '' E), ?_, ?_, h.splitOver.preimage_conn
    (d.image _ ((c.continuous_write a U).mono see))
    (image_subset_iff.mpr fun z hz => (c.decode (see hz)).2.1)⟩
  · have near : ∀ᶠ y in 𝓝 x, R y ≠ R x → R y ∈ E := by
      exact (show Tendsto R (𝓝 x) (𝓝 (R x)) from mapR.le).eventually
        (eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr m))
    filter_upwards [mem_nhdsWithin_of_mem_nhds vs, mem_nhdsWithin_of_mem_nhds near,
      self_mem_nhdsWithin] with y ys t yd
    refine ⟨_, t (fun eq => yd.2 ?_), c.write_read ys.2⟩
    rw [(h.unique a hx.1).unique (c.inj _ ys.2 (c.center _) eq) rfl]
    exact hx.2
  · intro y hy
    obtain ⟨z,hz,q⟩ := hy
    obtain ⟨t,⟨w,v,u⟩,rfl⟩ := (s hz).1
    have : y = t := (h.unique (π t) v).unique (q.symm.trans (c.write_read u)) rfl
    subst y
    exact sub t w v (.inr fun e => (s hz).2 (congrArg R e))

namespace Bindings
variable {ι : Type} {t : ι → ℂ → T} {M : Mesh ι}

lemma related (h : Bindings c U π A t M) (fits : M.Fits t)
    {i j} {z w} (hz : z ∈ patch) (hw : w ∈ patch)
    (eq : t i z = t j w) (n : t i z ∉ A) : M.Rel (i,z) (j,w) := by
  by_cases ne : i = j
  · subst j
    rw [h.inj i hz hw eq]; exact .refl _
  obtain ⟨a,s,hs,rfl⟩ := exists_edge hz (h.boundary hw eq ne)
  obtain ⟨b,r,hr,rfl⟩ := exists_edge hw (h.boundary hz eq.symm (Ne.symm ne))
  let e : Edge ι := (i,a)
  let f : Edge ι := (j,b)
  change stroke t e s = stroke t f r at eq
  change stroke t e s ∉ A at n
  have ne' : e ≠ f := fun q => ne (congrArg Prod.fst q)
  have twin : f = M.twin e := (h.link ne' _ (mem_image_of_mem _ (h.must_open hs n))).mp
    ⟨r,h.must_open hr (eq ▸ n),eq.symm⟩
  have stitch : M.Rel (i, edge a s) (j, edge b (1-s)) := by
    have out : e ∉ M.rim := fun m => ne' ((M.fixed m).symm.trans twin.symm)
    simpa only [h.side, ← twin] using Mesh.Rel.side out hs
  have q : edge b (1-s) = edge b r := h.inj j (edge_mem b (one_sub_mem hs)) hw
    ((fits.rel stitch).symm.trans eq)
  rwa [← q]

lemma presents [Finite ι] (h : Bindings c U π A t M) (fits : M.Fits t) :
    M.Presents t := by
  refine ⟨h.continuous, fits, h.covered, ?_⟩
  have := h.piece.compact
  have := h.piece.hausdorff
  have whole := h.piece.minus_marks h.cut h.finite
  obtain ⟨Y,_,_,q,r⟩ := M.exists_presents
  have := r.compact
  obtain ⟨p,d⟩ := r.desc fits
  have ct : Continuous p := r.continuous_iff.mpr fun i => (h.continuous i).congr (d i)
  suffices inj : Function.Injective p by
    exact fun i z j w hz hw eq => r.inj hz hw
      (inj ((d i hz).trans (eq.trans (d j hw).symm)))
  apply whole.crown ct
  · intro y
    obtain ⟨i,z,hz,rfl⟩ := r.surj y
    have m : MapsTo (q i) (interior patch) (p ⁻¹' ((π ⁻¹' U) \ A)) := by
      intro w hw
      rw [mem_preimage, show p (q i w) = t i w from d i (interior_subset hw)]
      refine ⟨h.maps i hw, fun a => ?_⟩
      obtain ⟨j,rfl⟩ := (h.good i).hit (interior_subset hw) a
      rw [← edge_zero] at hw
      exact edge_notMem_interior _ _ hw
    have cl := m.closure_of_continuousOn (by rw [closure_interior_patch]; exact r.continuous i)
    exact cl (by rwa [closure_interior_patch])
  · intro x hx
    obtain ⟨i,z,hz,rfl⟩ := h.covered x
    refine ⟨q i z, d i hz, fun y eq => ?_⟩
    obtain ⟨j,w,hw,rfl⟩ := r.surj y
    exact (r.fits.rel (h.related fits hz hw (eq.symm.trans (d j hw)) hx.2)).symm
  · intro x
    have f : (⋃ i, q i '' (patch ∩ (t i ⁻¹' {x}))).Finite :=
      finite_iUnion (fun i => ((finite_singleton x).of_injOn
        (f := t i) (fun _ hz => hz.2) ((h.inj i).mono inter_subset_left)).image _)
    apply f.subset
    intro y hy
    obtain ⟨i,z,hz,rfl⟩ := r.surj y
    exact mem_iUnion.mpr ⟨i,z,⟨hz,(d i hz).symm.trans hy⟩,rfl⟩

lemma fine [Finite ι] (h : Bindings c U π A t M) (fits : M.Fits t) :
    FineTri c U π M t := by
  refine ⟨⟨h.presents fits, fun x => ?_, ?_⟩, h.positive, ?_, ?_⟩
  · simpa only [h.side, stroke] using h.border x
  · intro i a z hz ha
    obtain ⟨g,r,q⟩ := (h.good i).model hz ha
    refine ⟨r.smooth.contDiffWithinAt.congr_of_eventuallyEq_of_mem q hz, ?_⟩
    rw [q.fderivWithin_eq_of_mem hz,
      fderivWithin_eq_fderiv (uniqueDiffOn_patch z hz) r.diff]
    simpa [Mesh.sign, h.positive] using r.pos
  · intro i
    obtain ⟨a,m,_⟩ := (h.good i).block
    exact ⟨a,m⟩
  · intro i
    obtain ⟨a,_,g,q,r⟩ := (h.good i).block
    exact fun _ hz _ hw eq => r.inj hz hw ((q hz).symm.trans ((congrArg _ eq).trans (q hw)))

end Bindings

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
