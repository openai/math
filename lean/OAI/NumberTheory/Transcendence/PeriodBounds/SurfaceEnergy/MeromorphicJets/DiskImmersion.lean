module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ImmersionGluing

/-!
# Restoring immersion across a disk
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

open Line BoundedFunctions

variable {f g h : S → ℂ} {c : Tile S} {x : S} {z : ℂ} {r R : ℝ} {W : Set S}
variable [IsSurface S]

lemma Coord.congr (hf : Coord f x) (e : f =ᶠ[𝓝 x] g) : Coord g x :=
  coord_iff.mpr ⟨hol_congr hf.1 e, by rw [← dh_congr e]; exact hf.dh_ne⟩

lemma tile_coord (hz : z ∈ c.source) :
    Coord f (c z) ↔ AnalyticAt ℂ (f ∘ c) z ∧ deriv (f ∘ c) z ≠ 0 := by
  rw [coord_iff,← read_hol c hz]
  refine and_congr_right fun hf => ?_
  rw [← dh_read c hz hf,Pi.div_apply]
  simp [(coords c (c.map_source hz)).dh_ne]

lemma Line.Mero.dh (hf : (bare S).Mero f x) : (K S).Mero (dh f) x := by
  have hh := chart x
  apply (read_mero hh (frame_dh hh)).mpr
  refine ((bare_read hh).mp hf).deriv.congr ?_
  filter_upwards [hh.across'.eventually hf.punct,
    mem_nhdsWithin_of_mem_nhds ((zoom (ch x) x).open_source.mem_nhds hh.source)] with z hz h
  rw [← dh_read _ h (bare_reg.mp hz),hh.coord_zoom, dh_delta]
  rfl

omit [IsSurface S] in
/-- Immersion target on set W. -/
def Restored (W : Set S) : Prop :=
  ∃ f, (∀ x, (bare S).Mero f x) ∧ ∀ x ∈ W, Coord f x

variable [CompactSpace S]

lemma finite_critical (hf : ∀ x, (bare S).Mero f x) (hx : Coord f x) :
    {y | y ∈ connectedComponent x ∧ ¬ Coord f y}.Finite := by
  have h := (frame_dh hx).step.live
  have ev (y) : ∀ᶠ z in 𝓝[≠] y, z ∈ connectedComponent x → Coord f z := by
    by_cases hy : y ∈ connectedComponent x
    · filter_upwards [(h.component (fun z => (hf z).dh) hy).ev_ne, (hf y).punct] using
        fun _ hn hr _ => coord_iff.mpr ⟨bare_reg.mp hr,hn⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        (isClosed_connectedComponent.isOpen_compl.mem_nhds hy)] using fun _ h hz => (h hz).elim
  simpa using finite_aux ev

lemma Restored.light (hs : Restored W) (x : S) :
    ∃ f, (∀ y, (bare S).Mero f y) ∧ (∀ y ∈ W, Coord f y) ∧
      {y | y ∈ connectedComponent x ∧ ¬ Coord f y}.Finite := by
  obtain ⟨f,hf,hw⟩ := hs
  let C := connectedComponent x
  by_cases ha : (W ∩ C).Nonempty
  · obtain ⟨y,hy,h⟩ := ha
    exact ⟨_,hf,hw, by rw [connectedComponent_eq h]; exact finite_critical hf (hw y hy)⟩
  classical
  have hC : IsClopen C :=
    letI := ChartedSpace.locallyConnectedSpace ℂ S
    isClopen_connectedComponent
  have hit : Hits {y | y ≠ x} := by
    intro y
    by_cases h : y = x
    · subst y
      have := punct x
      exact Filter.nonempty_of_mem (f := 𝓝[≠] x) (inter_mem (mem_nhdsWithin_of_mem_nhds
        (hC.isOpen.mem_nhds mem_connectedComponent)) self_mem_nhdsWithin)
    · exact ⟨y,mem_connectedComponent,h⟩
  obtain ⟨P,hp,h⟩ := hit.small
  obtain ⟨g,hx,hg,-⟩ := needle_coord hp (x := x) (fun e => h e rfl)
  let k := C.piecewise g f
  have yes y (hy : y ∈ C) : g =ᶠ[𝓝 y] k :=
    (hC.isOpen.eventually_mem hy).mono fun _ h => (piecewise_eq_of_mem _ _ _ h).symm
  have no y (hy : y ∉ C) : f =ᶠ[𝓝 y] k :=
    (hC.compl.isOpen.eventually_mem hy).mono fun _ h => (piecewise_eq_of_notMem _ _ _ h).symm
  have hk y : (bare S).Mero k y := by
    by_cases hy : y ∈ C
    · exact (hg y).congr ((yes y hy).filter_mono nhdsWithin_le_nhds)
    · exact (hf y).congr ((no y hy).filter_mono nhdsWithin_le_nhds)
  exact ⟨k,hk,fun y hy => (hw y hy).congr (no y (fun h => ha ⟨y,hy,h⟩)),
    finite_critical hk (hx.congr (yes x mem_connectedComponent))⟩

omit [CompactSpace S] [IsSurface S] in
lemma Basin.band (hc : Basin c R) (hr : 0 < r) (hR : r < R)
    (hf : {y | y ∈ connectedComponent (c 0) ∧ ¬ Coord f y}.Finite) :
    ∃ b, r < b ∧ b ≤ R ∧ ∀ z ∈ hoop r b, Coord f (c z) := by
  let d := (fun y => ‖c.symm y‖) '' {y | y ∈ connectedComponent (c 0) ∧ ¬ Coord f y}
  have hd : dᶜ ∈ 𝓝[>] r :=
    nhdsGT_le_nhdsNE r (nhdsNE_le_cofinite r (by simpa [mem_cofinite,d] using hf.image (fun y => ‖c.symm y‖)))
  obtain ⟨b,hb,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hd
  refine ⟨min b R,lt_min hb hR,min_le_right .., fun z hz => ?_⟩
  have hz' : z ∈ ball 0 R := mem_ball_zero_iff.mpr (lt_min_iff.mp hz.2).2
  by_contra hn
  exact hs ⟨hz.1,(lt_min_iff.mp hz.2).1⟩ ⟨_,⟨hc.comp (hr.trans hR) ⟨_,hz',rfl⟩,hn⟩,
    congrArg norm (c.left_inv (hc.on_ball hz'))⟩

-- Only require outside control on W \ inside, a compact.
omit [CompactSpace S] in
private lemma glue {t : ℝ} {G : ℂ → ℂ} (hc : Basin c R) (ht : 0 < t) (htr : t < r) (hr : r < R)
    (safe : W ⊆ outside c t)
    (hf : ∀ y ∈ outside c r, (bare S).Mero f y)
    (good : ∀ y ∈ W \ inside c R, Coord f y)
    (hG : MeromorphicAt G 0) (hol : AnalyticOnNhd ℂ G (hoop 0 R))
    (nonzero : ∀ z ∈ hoop t R, G z ≠ 0)
    (prim : ∀ z ∈ hoop r R, HasDerivAt (f ∘ c) (G z) z) :
    Restored W := by
  obtain ⟨F,hF,dF,eq⟩ := extendPrim (ht.trans htr).le hr hG hol prim
  classical
  let k := (inside c R).piecewise (F ∘ c.symm) f
  have kin y (hy : y ∈ inside c R) : F ∘ c.symm =ᶠ[𝓝 y] k :=
    (hc.op.eventually_mem hy).mono fun _ h => (piecewise_eq_of_mem _ _ _ h).symm
  have kout y (hy : y ∉ inside c R) : f =ᶠ[𝓝 y] k := by
    filter_upwards [(hc.mono hr.le).out.eventually_mem (out_in hr hy)] with x hx
    by_cases h : x ∈ inside c R
    · obtain ⟨ha,hb⟩ := hc.overlap hr h hx
      simp [k,h,eq hb,c.right_inv ha]
    · simp [k,h]
  have aF : AnalyticOnNhd ℂ F (hoop 0 R) := DifferentiableOn.analyticOnNhd
    (fun z hz => (dF z hz).differentiableAt.differentiableWithinAt) open_hoop
  refine ⟨k,fun y => ?_,fun y hy => ?_⟩
  · by_cases hi : y ∈ inside c R
    · refine Mero.congr ?_ ((kin y hi).filter_mono nhdsWithin_le_nhds)
      obtain ⟨z,hz,rfl⟩ := hi
      have h := hc.on_ball hz
      refine bare_comp ?_ (c.hol_symm (c.map_source h))
      rw [c.left_inv h]
      obtain rfl|hn := eq_or_ne z 0
      · exact hF
      · exact (aF z ⟨norm_pos_iff.mpr hn,mem_ball_zero_iff.mp hz⟩).meromorphicAt
    · exact (hf y (out_in hr hi)).congr ((kout y hi).filter_mono nhdsWithin_le_nhds)
  · by_cases hi : y ∈ inside c R
    · refine Coord.congr ?_ (kin y hi)
      obtain ⟨ha,hb⟩ := hc.overlap (htr.trans hr) hi (safe hy)
      have hh := coords c ha
      have h := hoop_mono ht.le le_rfl hb
      refine coord_iff.mpr ⟨(holAt_iff_analyticAt.mpr (aF _ h)).comp y hh.1, ?_⟩
      rw [dh_chain (aF _ h) hh.1,(dF _ h).deriv]
      exact mul_ne_zero (nonzero _ hb) hh.dh_ne
    · exact (good y ⟨hy,hi⟩).congr (kout y hi)

lemma Basin.restore (hc : Basin c R) (hr : 0 < r) (hR : r < R)
    (hw : IsCompact W) (hn : c 0 ∉ W)
    (hs : Restored (W \ inside c r)) :
    Restored W := by
  obtain ⟨f,hf,hfw,hfin⟩ := hs.light (c 0)
  obtain ⟨b,hb,hbR,band⟩ := hc.band hr hR hfin
  obtain ⟨R',hrR,hRb⟩ := exists_between hb
  obtain ⟨s,hrs,hsR⟩ := exists_between hrR
  have hc' := hc.mono (hRb.le.trans hbR)
  have hz0 := hc.on_ball (mem_ball_self (hr.trans hR))
  obtain ⟨t,ht,htr,safe⟩ : ∃ t > 0, t < r ∧ W ⊆ outside c t := by
    obtain ⟨u,hu,h⟩ := nhds_basis_closedBall.mem_iff.mp
      ((c.continuousAt hz0) (hw.isClosed.isOpen_compl.mem_nhds hn))
    obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hu hr)
    obtain ⟨htu,htr⟩ := lt_min_iff.mp ht'
    refine ⟨t,ht,htr,fun y hy => ?_⟩
    rintro ⟨z,hz,rfl⟩
    exact h (closedBall_subset_closedBall htu.le hz) hy
  have ho := (hc'.mono hsR.le).out
  obtain ⟨ε,he,st⟩ := BoundedFunctions.stable ho (hw.inter_right hc'.op.isClosed_compl)
    (fun _ hy => out_in hsR hy.2)
    (fun y hy => hfw y ⟨hy.1,fun h => hy.2 (image_mono (ball_subset_ball hrR.le) h)⟩)
  have good z (hz : z ∈ hoop r b) :=
    (tile_coord ((hc.mono hbR).on_ball (hoop_ball hz))).mp (band z hz)
  obtain ⟨h,G,sm,mG,aG,nG,eq⟩ := hc'.gush ht htr hrs hsR hRb
    (F := deriv (f ∘ c)) (fun z hz => (good z hz).1.deriv)
    (fun z hz => (good z hz).2) (half_pos he)
  refine glue hc' ht (htr.trans hrs) hsR safe
    (fun y hy => (hf y).add (bare_mero (h.hol ho hy))) (st h (sm.trans_lt (half_lt_self he)))
    mG aG nG ?_
  intro z hz
  rw [← eq z hz]
  exact (good z (hoop_mono hrs.le hRb.le hz)).1.differentiableAt.hasDerivAt.add
    (h.read ho (hc'.on_ball (hoop_ball hz)) (hc'.region hz)).differentiableAt.hasDerivAt

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
