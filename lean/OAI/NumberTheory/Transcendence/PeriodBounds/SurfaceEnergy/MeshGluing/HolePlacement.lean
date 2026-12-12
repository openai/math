module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Reciprocity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.DiskGeometry
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Metric

/-!
# Placing a hole

Profile in an oriented patch, and inner radius condition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

section

variable {p : ℂ → S} {w : ℝ} {r : ℂ → ℂ} {P : Port S}

private theorem scale (P : Port S) (w : ℝ) :
    closedBall (0:ℂ) (P.add w).radius =
      (fun x => P.radius • x) '' closedBall (0:ℂ) (Real.exp w) := by
  rw [P.radius_add]
  rw [Metric.smul_image_closedBall P.radius_pos.ne']
  simp [abs_of_pos P.radius_pos]

theorem Sits.restrict (h : Sits w r p P) {s} (hs : s ≤ w) : Sits s r p P where
  into _ hz := h.into (hz.trans (Real.exp_le_exp.mpr hs))
  sound := P.sound_mono h.sound hs
  atPoint _ hz := h.atPoint _ (hz.trans (Real.exp_le_exp.mpr hs))

theorem Sits.patch_subset (h : Sits w r p P) :
    r '' closedBall 0 (Real.exp w) ⊆ interior patch :=
  image_subset_iff.mpr fun _ hz => h.into (mem_closedBall_zero_iff.mp hz)

theorem Sits.inner_subset (h : Sits w r p P) (hw : 0 ≤ w) :
    r '' closedBall 0 1 ⊆ interior patch := by
  simpa using (h.restrict hw).patch_subset

theorem Sits.center (h : Sits w r p P) : P.center = p (r 0) := by
  simpa [Port.center] using h.atPoint 0 (by simp [(Real.exp_pos _).le])

theorem Sits.collar (h : Sits w r p P) :
    (P.add w).disk = p '' (r '' closedBall 0 (Real.exp w)) := by
  rw [Port.disk, scale, image_image, image_image]
  exact image_congr fun _ hz => h.atPoint _ (mem_closedBall_zero_iff.mp hz)

theorem Sits.disk (h : Sits w r p P) (hw : 0 ≤ w) :
    P.disk = p '' (r '' closedBall 0 1) := by
  simpa using (h.restrict hw).collar

theorem Sits.here (h : Sits w r p P) :
    (P.add w).disk ⊆ p '' interior patch := h.collar ▸ image_mono h.patch_subset

theorem sits_of_here (hs : (P.add w).sound)
    (h : (P.add w).disk ⊆ p '' interior patch) : ∃ r, Sits w r p P := by
  rw [Port.disk, scale, image_image] at h
  choose! r hr e using image_subset_iff.mp h
  exact ⟨r,fun _ hz => hr (mem_closedBall_zero_iff.mpr hz),hs,
    fun _ hz => (e (mem_closedBall_zero_iff.mpr hz)).symm⟩

theorem Sits.map [IsSurface S]
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    (h : Sits w r p P)
    (e : OpenPartialHomeomorph S T)
    (he : ∀ x ∈ e.source, HolAt e x)
    (src : MapsTo p (interior patch) e.source)
    {q : ℂ → T} (eq : EqOn (e ∘ p) q (interior patch)) :
    ∃ Q, Sits w r q Q := by
  let d := Tile.ofHol (P.tile.trans e) fun z hz =>
    (he _ hz.2).comp _ (P.tile.hol hz.1)
  refine ⟨⟨d,P.level⟩,h.into,?_,fun z hz => ?_⟩
  · intro x hx
    refine ⟨h.sound hx,?_⟩
    change e.source (P.tile x)
    obtain ⟨z,hz,ez⟩ := h.here (show P.tile x ∈ _ from ⟨x,hx,rfl⟩)
    rw [← ez]
    exact src hz
  · exact (congrArg e (h.atPoint z hz)).trans (eq (h.into hz))

end

variable {ι : Type} {M : Mesh ι} {p : ι → ℂ → S} {w : ℝ}

section
variable {r : ι → ℂ → ℂ} {P : ι → Port S}

theorem legal_puff (hp : M.Presents p) (h : ∀ i, Sits w (r i) (p i) (P i)) :
    Legal (puff P w) where
  sound i := (h i).sound
  disjoint {i j} hn := disjoint_left.mpr fun _ hi hj => by
    obtain ⟨z,hz,rfl⟩ := (h i).here hi
    obtain ⟨u,hu,e⟩ := (h j).here hj
    exact hn (hp.eq_of_mem_interior hz (interior_subset hu) e.symm).1

theorem rig (hp : M.Presents p) (hw : 0 < w)
    (h : ∀ i, Sits w (r i) (p i) (P i)) : Rig p w r P where
  cover := hp.surj
  sits := h
  legal := (legal_puff hp h).puff_base hw.le
  width := (legal_puff hp h).width hw
  loaded x := by
    obtain ⟨i,z,hz,rfl⟩ := hp.surj x
    have hc := convex_patch.isPreconnected.image _ (hp.continuous i)
    exact ⟨i,hc.subset_connectedComponent ⟨_,hz,rfl⟩
      ⟨_,(h i).zero,(h i).center.symm⟩⟩

end

/-! ## Inner radius -/

section

variable {i : ι} {r : ℂ → ℂ} {P : Port S} {ρ : ℝ}

theorem Sits.pudgy_interior (h : Sits w r (p i) P)
    (hw : 0 ≤ w) (hρ : InnerRadiusBound ρ r) :
    closedBall (r 0) ρ ⊆ interior patch :=
  fun _ hz => h.inner_subset hw (hρ hz)

theorem Sits.size (h : Sits w r (p i) P)
    (hw : 0 ≤ w) (hρ : 0 < ρ) (size : RadiusCriterion ρ r) :
    closedBall (r 0) ρ ⊆ interior patch ∧
    ∃ z ∈ r '' closedBall 0 1, ρ ≤ dist z (r 0) := by
  refine Or.elim size (fun fat => ?_) id
  obtain ⟨z,hz⟩ : (sphere (r 0) ρ).Nonempty := NormedSpace.sphere_nonempty.mpr hρ.le
  exact ⟨h.pudgy_interior hw fat, z, fat (sphere_subset_closedBall hz),
    (mem_sphere.mp hz).ge⟩

theorem Sits.pudgy_tread (h : Sits w r (p i) P) (hp : M.Presents p)
    (hw : 0 ≤ w) (hρ : InnerRadiusBound ρ r) {cap : ℝ} (hcap : 0 < cap) (hc : ρ < cap)
    {x} (hx : tread p cap P.center x ≤ ρ) : x ∈ P.disk := by
  rw [h.center] at hx
  obtain ⟨z,hz,rfl⟩ := hp.lift_closedBall hcap (h.pudgy_interior hw hρ) hc hx
  exact (h.disk hw).symm ▸ mem_image_of_mem _ (hρ hz)

theorem Sits.pudgy_of_inner (h : Sits w r (p i) P) (hp : M.Presents p)
    (hw : 0 ≤ w) (hρ : 0 ≤ ρ)
    (inner : ∀ z ∈ closedBall (r 0) ρ, z ∈ patch → p i z ∈ P.disk) :
    InnerRadiusBound ρ r := by
  rw [h.disk hw] at inner
  have hz z (hz : z ∈ closedBall (r 0) ρ) (hpz : z ∈ patch) : z ∈ r '' closedBall 0 1 := by
    obtain ⟨x,hx,ex⟩ := inner z hz hpz
    exact (hp.eq_of_mem_interior (h.inner_subset hw hx) hpz ex).2 ▸ hx
  have sub z (hzc : z ∈ closedBall (r 0) ρ) (hpz : z ∈ patch) : z ∈ interior patch :=
    h.inner_subset hw (hz z hzc hpz)
  have ib : closedBall (r 0) ρ ⊆ interior patch :=
    (convex_closedBall ..).isPreconnected.subset_left_of_subset_union isOpen_interior
      isClosed_patch.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
      (fun z h => (em (z ∈ patch)).imp_left (sub z h))
      ⟨_,mem_closedBall_self hρ,sub _ (mem_closedBall_self hρ) h.zero⟩
  exact fun _ h => hz _ h (interior_subset (ib h))

theorem Sits.pudgy_tread_iff (h : Sits w r (p i) P) (hp : M.Presents p)
    (hw : 0 ≤ w) (hρ : 0 ≤ ρ) {cap : ℝ} (hc : ρ < cap) :
    InnerRadiusBound ρ r ↔ {x | tread p cap P.center x ≤ ρ} ⊆ P.disk := by
  refine ⟨fun p => fun _ hx => h.pudgy_tread hp hw p (hρ.trans_lt hc) hc hx,
    fun s => h.pudgy_of_inner hp hw hρ (fun z hz hpz => s ?_)⟩
  change tread p cap P.center (p i z) ≤ ρ
  rw [h.center]
  exact (tread_step _ _ _ h.zero hpz).trans (mem_closedBall'.mp hz)

end

section
variable {T κ : Type} [TopologicalSpace T] [ChartedSpace ℂ T] {q : κ → ℂ → T}
  {P : ι → Port S} {Q : κ → Port T}
  {e : S → T} {U : Set S}

private theorem footprint
    {k : ι → κ} {r : κ → ℂ → ℂ} {N : Mesh κ}
    (hp : M.Presents p) (hq : N.Presents q)
    (move : ∀ i, ∀ z ∈ patch, p i z ∈ U → e (p i z) = q (k i) z)
    (hw : 0 ≤ w)
    (hP : ∀ i, Sits w (r (k i)) (p i) (P i))
    (hQ : ∀ j, Sits w (r j) (q j) (Q j)) :
    MapsTo e (U ∩ ocean P) (ocean Q) ∧
    ∀ i, MapsTo e (U ∩ (P i).disk) (Q (k i)).disk := by
  constructor
  · rintro x ⟨hx,hxo⟩
    obtain ⟨i,z,hz,rfl⟩ := hp.surj x
    rw [move i z hz hx, mem_ocean]
    intro j
    rw [(hQ j).disk hw]
    rintro ⟨u,hu,he⟩
    obtain ⟨rfl,rfl⟩ := hq.eq_of_mem_interior ((hQ j).inner_subset hw hu) hz he
    apply mem_ocean.mp hxo i
    rw [(hP i).disk hw]
    exact mem_image_of_mem _ hu
  · intro i
    rw [(hP i).disk hw, (hQ (k i)).disk hw]
    rintro _ ⟨hx,z,hz,rfl⟩
    rw [move i z (interior_subset ((hP i).inner_subset hw hz)) hx]
    exact mem_image_of_mem _ hz

theorem reads
    {k : ι → κ} {r : κ → ℂ → ℂ} {N : Mesh κ}
    (hp : M.Presents p) (hq : N.Presents q)
    (hw : 0 < w)
    (hP : ∀ i, Sits w (r (k i)) (p i) (P i))
    (hQ : ∀ j, Sits w (r j) (q j) (Q j))
    (he : Hol e)
    (move : ∀ i, ∀ z ∈ patch, e (p i z) = q (k i) z) :
    Reads P Q e k := by
  obtain ⟨o,d⟩ := footprint (e := e) (k := k) (U := univ) hp hq
    (fun i z hz _ => move i z hz) hw.le hP hQ
  simp only [univ_inter] at o d
  refine ⟨he,o,d,fun i z => ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hw)] with s hs
  rw [((hP i).rimPoint hs z).2, ((hQ (k i)).rimPoint hs z).2]
  exact move i _ (interior_subset ((hP i).rimPoint hs z).1)

theorem Crossing.passage
    {q : ι → ℂ → T} {Q : ι → Port T}
    {r : ι → ℂ → ℂ} {N : Mesh ι}
    (h : Crossing U e p q)
    (hp : M.Presents p) (hq : N.Presents q)
    (hw : 0 ≤ w)
    (hP : ∀ i, Sits w (r i) (p i) (P i))
    (hQ : ∀ j, Sits w (r j) (q j) (Q j))
    (hu : IsOpen U)
    (he : ∀ x ∈ U, HolAt e x) :
    Passage U e P Q := by
  obtain ⟨o,d⟩ := footprint (e := e) (k := id) hp hq (fun i _ => h.move i) hw hP hQ
  exact ⟨hu,he,o,d⟩

end

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
