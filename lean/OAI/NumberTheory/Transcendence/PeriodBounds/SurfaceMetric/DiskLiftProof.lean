module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLift
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.DiskGeometry
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.FiniteMaps

/-!
# Lifting ports

Proof of `Signal`. Also `Fly` API for single ports.

Use Well.Ports (buffer etc.), Mathlib covering-space theory,
and our Tile / Hull material (`FiniteSurfaceMaps`). Compare related lifts
in SurfaceEnergy (e.g., MetricMesh.Sheets for patches) and ReturnBounds;
here the focus is on coordinate disks through arbitrary surface covers.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open SurfaceEnergy Metric Set Filter Topology

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

/-- `q` lifts `p`. -/
structure Fly (b : T → S) (p : Port S) (q : Port T) : Prop where
  sound : q.sound
  level : q.level = p.level
  disk : ∀ z ∈ closedBall (0 : ℂ) p.radius, b (q.tile z) = p.tile z

variable {p : Port S} {q r : Port T} {b : T → S} {z : ℂ}

namespace Fly

lemma radius (h : Fly b p q) : q.radius = p.radius := congrArg Real.exp h.level

lemma center (h : Fly b p q) : b q.center = p.center :=
  h.disk _ (mem_closedBall_self p.radius_pos.le)

lemma source (h : Fly b p q) : closedBall (0 : ℂ) p.radius ⊆ q.tile.source := by
  rw [← h.radius]
  exact h.sound

lemma mem (h : Fly b p q) (hz : z ∈ closedBall (0 : ℂ) p.radius) : q.tile z ∈ q.disk :=
  ⟨z, by rwa [h.radius], rfl⟩

lemma maps (h : Fly b p q) : MapsTo b q.disk p.disk := by
  rintro _ ⟨z, hz, rfl⟩
  rw [h.radius] at hz
  exact ⟨z, hz, (h.disk _ hz).symm⟩

lemma same (h : Fly b p q) (h' : Fly b p r) (hp : p.sound)
    (hc : IsCoveringMapOn b p.disk) (hz : z ∈ closedBall (0 : ℂ) p.radius)
    (he : q.tile z = r.tile z) :
    EqOn q.tile r.tile (closedBall (0 : ℂ) p.radius) := by
  let A := closedBall (0 : ℂ) p.radius
  let f : C(A, S) := ⟨_, (p.tile.continuousOn.mono hp).domRestrict⟩
  let g : C(A, T) := ⟨_, (q.tile.continuousOn.mono h.source).domRestrict⟩
  let k : C(A, T) := ⟨_, (r.tile.continuousOn.mono h'.source).domRestrict⟩
  have cv : Convex ℝ A := convex_closedBall ..
  have := cv.contractibleSpace ⟨z, hz⟩
  have := cv.locallyPathConnectedSpace
  have e : g = k :=
    (hc.existsUnique_continuousMap_lifts f (a₀ := ⟨z,hz⟩) (h.disk z hz)
      (fun w => ⟨_, w.property, rfl⟩)).unique
      ⟨rfl, funext fun w => h.disk _ w.property⟩
      ⟨he.symm, funext fun w => h'.disk _ w.property⟩
  exact fun w hw => DFunLike.congr_fun e ⟨w, hw⟩

private lemma even_open {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (f : E → B) :
    IsOpen {x | IsEvenlyCovered f x ↥(f ⁻¹' {x})} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨d, U, hx, o, o', e⟩
  exact mem_of_superset (o.mem_nhds hx) fun _ hy =>
    IsEvenlyCovered.to_isEvenlyCovered_preimage ⟨d, U, hy, o, o', e⟩

variable [IsSurface S] [IsSurface T]

omit [IsSurface T] in
lemma germ (h : Fly b p q) (hb : Hol b) (hp : p.sound) (hz : z ∈ closedBall (0 : ℂ) p.radius) :
    b ∘ q.tile =ᶠ[𝓝 z] p.tile := by
  have hf : ∃ᶠ w in 𝓝[≠] z, w ∈ ball (0 : ℂ) p.radius := by
    by_cases h' : z ∈ ball (0 : ℂ) p.radius
    · exact (eventually_nhdsWithin_of_eventually_nhds (isOpen_ball.mem_nhds h')).frequently
    rw [frequently_nhdsWithin_iff]
    rw [← closure_ball _ p.radius_pos.ne'] at hz
    exact (mem_closure_iff_frequently.mp hz).mono fun w hw => ⟨hw, ne_of_mem_of_not_mem hw h'⟩
  exact (FiniteSurfaceMaps.dichotomy ((hb _).comp _ (q.tile.hol (h.source hz)))
    (p.tile.hol (hp hz))).resolve_right (hf.mono fun _ hw => h.disk _ (ball_subset_closedBall hw))

lemma lift (hb : Hol b) (hp : p.sound) (hc : IsCoveringMapOn b p.disk)
    (hz : z ∈ closedBall (0 : ℂ) p.radius) {t} (ht : b t = p.tile z) :
    ∃ q, Fly b p q ∧ q.tile z = t ∧ q.tile.source ⊆ p.tile.source ∧
      EqOn (b ∘ q.tile) p.tile q.tile.source := by
  obtain ⟨s, hs, a, u⟩ := (hp.buffer (even_open b) hc).exists_gt
  let A := ball (0 : ℂ) (p.add s).radius
  have sub : A ⊆ p.tile.source := ball_subset_closedBall.trans a
  have i : closedBall (0 : ℂ) p.radius ⊆ A :=
    closedBall_subset_ball (by simpa using p.radius_strictMono hs)
  let c := p.tile.sub _ isOpen_ball sub
  have e : c.source = A := Tile.sub_source ..
  have cov : IsCoveringMapOn b c.target := by
    rw [Tile.sub_target]
    rintro _ ⟨w, hw, rfl⟩
    exact u ⟨w, ball_subset_closedBall hw, rfl⟩
  have simply : SimplyConnectedSpace c.source := by
    rw [e]
    have : ContractibleSpace A := (convex_ball ..).contractibleSpace ⟨_, i hz⟩
    infer_instance
  obtain ⟨d, hd, he, eqn⟩ := FiniteSurfaceMaps.lift_tile hb c cov simply
    (z := z) (by rw [e]; exact i hz) ht
  rw [e] at hd eqn
  exact ⟨⟨d, p.level⟩, ⟨i.trans hd.ge, rfl, fun _ h => eqn (i h)⟩,
    he, hd.le.trans sub, eqn.mono hd.le⟩

end Fly

variable {I K : Type} {P : I → Port S} {Q : K → Port T} {σ : K → I}

namespace DiskLifts

lemma flies (h : DiskLifts b P Q σ) (j : K) :
    Fly b (P (σ j)) (Q j) :=
  ⟨h.legal.sound j, h.level j, by
    simpa only [Port.radius, h.level] using h.disk j⟩

private lemma over (h : DiskLifts b P Q σ) {i : I} {j : K} (e : σ j = i) :
    Fly b (P i) (Q j) :=
  e ▸ h.flies j

private lemma emit (h : DiskLifts b P Q σ)
    (germs : ∀ j, ∀ z ∈ closedBall (0 : ℂ) (Q j).radius,
      b ∘ (Q j).tile =ᶠ[𝓝 z] (P (σ j)).tile)
    (runs : ∀ i, ∀ z ∈ closedBall (0 : ℂ) (P i).radius,
      SurjOn (fun j => (Q j).tile z) (σ ⁻¹' {i}) (b ⁻¹' {(P i).tile z})) :
    Broadcast b P Q σ := by
  refine ⟨h, germs, fun i z hz => ⟨?_, ?_, runs _ _ hz⟩, ?_⟩
  · intro j hj
    exact (h.over hj).disk z hz
  · intro j hj k hk e
    by_contra ne
    exact disjoint_left.mp (h.legal.disjoint ne) ((h.over hj).mem hz)
      ((congrArg _ e.symm).mp ((h.over hk).mem hz))
  · ext t
    rw [mem_preimage, mem_ocean, mem_ocean]
    refine ⟨fun ht j hm => ht _ ((h.flies j).maps hm), ?_⟩
    rintro ht i ⟨w, hw, he⟩
    obtain ⟨j, hj, rfl⟩ := runs _ _ hw (a := t) he.symm
    exact ht _ ((h.over hj).mem hw)

lemma upgrade [IsSurface S] [IsSurface T] (h : DiskLifts b P Q σ)
    (hb : Hol b) (hp : Legal P) (hc : ∀ i, IsCoveringMapOn b (P i).disk) :
    Broadcast b P Q σ := by
  apply h.emit
  · intro j z hz
    rw [(h.flies j).radius] at hz
    exact (h.flies j).germ hb (hp.sound _) hz
  · intro i z hz t ht
    obtain ⟨q, hq, he, -⟩ := Fly.lift hb (hp.sound i) (hc i) hz ht
    obtain ⟨j, hj, hj'⟩ := h.complete i q.center hq.center
    exact ⟨j, hj, ((h.over hj).same hq (hp.sound i) (hc i)
      (mem_closedBall_self (P i).radius_pos.le) hj' hz).trans he⟩

end DiskLifts

namespace Broadcast

lemma lift [IsSurface S] [IsSurface T] (hb : Hol b) (hp : Legal P)
    (hc : ∀ i, IsCoveringMapOn b (P i).disk) :
    ∃ Q : Landing b P → Port T,
      Broadcast b P Q Sigma.fst ∧ (∀ j, (Q j).center = j.2) ∧
      (∀ j, (Q j).tile.source ⊆ (P j.1).tile.source ∧
        EqOn (b ∘ (Q j).tile) (P j.1).tile (Q j).tile.source) := by
  choose Q hq cen more using fun j : Landing b P => Fly.lift hb (hp.sound j.1) (hc _)
    (mem_closedBall_self (P j.1).radius_pos.le) j.2.property
  refine ⟨Q, DiskLifts.upgrade ?_ hb hp hc, cen, more⟩
  refine ⟨⟨fun j => (hq j).sound, ?_⟩, fun j => (hq j).level, ?_, ?_⟩
  · rintro ⟨i,t⟩ ⟨i',t'⟩ ne
    rw [disjoint_left]
    intro y hy hy'
    have h := hq ⟨i,t⟩
    have h' := hq ⟨i',t'⟩
    obtain rfl : i = i' := by
      by_contra neq
      exact disjoint_left.mp (hp.disjoint neq) (h.maps hy) (h'.maps hy')
    obtain ⟨z,hz,rfl⟩ := hy
    obtain ⟨w,hw,ew⟩ := hy'
    rw [h.radius] at hz
    rw [h'.radius] at hw
    obtain rfl : z = w := (P i).tile.injOn (hp.sound i hz) (hp.sound i hw)
      ((h.disk _ hz).symm.trans ((congrArg b ew.symm).trans (h'.disk _ hw)))
    have e := h.same h' (hp.sound i) (hc i) hz ew.symm (mem_closedBall_self (P i).radius_pos.le)
    rw [cen, cen] at e
    exact ne (congrArg _ (show t = t' from Subtype.ext e))
  · intro j; rw [(hq j).radius]; exact (hq j).disk
  · exact fun i t ht => ⟨⟨i, t, ht⟩, rfl, cen _⟩

private lemma shrinks {s : ℝ} (hs : s ≤ 0) (p : Port S) :
    closedBall (0 : ℂ) (p.add s).radius ⊆ closedBall 0 p.radius :=
  closedBall_subset_closedBall (by simpa using p.radius_mono hs)

lemma shrink {s : ℝ} (h : Broadcast b P Q σ) (hs : s ≤ 0) :
    Broadcast b (puff P s) (puff Q s) σ := by
  refine DiskLifts.emit ?_ (fun j z hz => h.germ j z (shrinks hs _ hz))
    (fun i z hz => (h.bij i z (shrinks hs _ hz)).surjOn)
  refine ⟨Legal.puff_mono ?_ hs, ?_, fun j z hz => h.disk j z (shrinks hs _ hz), h.complete⟩
  · simpa using h.legal
  · intro j
    simp only [puff_apply, Port.level_add, h.level]

lemma reads (h : Broadcast b P Q σ) (hb : Hol b) : Reads Q P b σ := by
  refine ⟨hb, ?_, fun j => (h.toDiskLifts.flies j).maps, ?_⟩
  · rw [← h.ocean]
    exact fun _ hx => hx
  intro j z
  have cont : Continuous (fun s => (Q j).offset s z) :=
    (Q j).continuous_offset.comp (continuous_id.prodMk continuous_const)
  refine eventually_nhdsWithin_of_eventually_nhds ?_
  filter_upwards [(cont.tendsto 0).eventually (h.germ j _ (by simp [mem_closedBall]))] with s hs
  have e : (P (σ j)).offset s z = (Q j).offset s z := by
    simp only [Port.offset, Port.radius, Port.level_add, h.level]
  rw [Port.read_eq, Port.read_eq, e]
  exact hs

end Broadcast

theorem Signal.of_prerequisites : Signal :=
  { lift := Broadcast.lift
    upgrade := fun hb hp hc h => h.upgrade hb hp hc
    puff := fun _ h => h.shrink
    reads := fun hb h => h.reads hb }

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
