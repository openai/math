module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.GluingData
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.TentBound
import all OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Reciprocity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.ProductsAndCollars
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.MaximumPrinciple
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.BoundTransfer

/-!
# The gluing estimate

The uniform-collar case reuses `MeshGluing.Gluing`. For the other case
we can avoid layers by *anchoring*: cover the changed seams
by extra disks with controlled collar. A flux reciprocity argument
(now with these disks, used one at a time, to pay for the comparison)
became the input `Anchor`; in particular, unlike in the wide tent
argument (`Awning`), the harmonic barrier can now be made to
actually vanish on the original holes. Again tracking for sampled
data does heavy lifting in getting the quantitative conclusion.

Private import of our own Reciprocity to reuse the discrepancy estimate
(`discrepancy`, technical two-geometry comparison along a slide).
Already a build dep via Awning.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

universe u

/-- Auxiliary disks covering a locus of interest. Through their collars
of width 1 they miss all the original holes. -/
structure Hooks
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {ι κ : Type}
    (P : ι → Port S) (s : Set S) (H : κ → Port S) : Prop where
  cover (x) : x ∈ s → ∃ j, x ∈ (H j).disk
  sound (j) : ((H j).add 1).sound
  clear (j) : ((H j).add 1).disk ⊆ ocean P

/-- EmbeddingLaw reciprocity estimate, using these anchors. -/
class Anchor : Prop where
  bound
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [CompactSpace T]
      {ι κ : Type} [Finite ι] [Finite κ]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
      {P : ι → Port S} {Q : ι → Port T} {U : Set S} {e : S → T}
      (hp : Legal P) (hq : Legal Q) (ld : Loaded P)
      (pass : Passage U e P Q)
      (read : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i z,
        (P i).read s z ∈ U ∧ e ((P i).read s z) = (Q i).read s z)
      {a : X} {x : ι → X} {E B : ℝ} (hE : 0 ≤ E)
      (cmp : ∀ t (u : S → X) (v : T → X),
        Filled P (slide (fun _ => a) x t) u → Filled Q (slide (fun _ => a) x t) v →
        ∀ y ∈ U, dist (u y) (v (e y)) ≤ E)
      {H : κ → Port S} (hh : Hooks P Uᶜ H)
      (bd : ∀ u, Filled P (fun i => dist a (x i)) u →
        ∀ j, ∀ y ∈ ((H j).add 1).disk, u y ≤ B) :
    |fee P x - fee Q x| ≤ (2 * E) * ((Nat.card κ:ℝ) * (2 * Real.pi * B))

private theorem edgeCover {δ : ℝ} (hd : 0 < δ) :
    ∃ (I : Type) (_ : Finite I) (z : I → unitInterval),
      ∀ j, ∀ t ∈ Icc (0:ℝ) 1, ∃ i, dist (edge j t) (edge j (z i)) ≤ δ := by
  let U (x : unitInterval) := ⋂ j, {t | dist (edge j t) (edge j x) < δ}
  obtain ⟨I, hI⟩ := isCompact_Icc (a := (0:ℝ)) (b := 1) |>.elim_finite_subcover U
    (fun _ => isOpen_iInter_of_finite fun j =>
      isOpen_lt ((continuous_edge j).dist continuous_const) continuous_const)
    (fun t ht => mem_iUnion.mpr ⟨⟨t, ht⟩, mem_iInter.mpr fun j => by
      simpa only [mem_ofPred, dist_self]⟩)
  refine ⟨I, inferInstance, Subtype.val, fun j t ht => ?_⟩
  obtain ⟨i, hi, hm⟩ := mem_iUnion₂.mp (hI ht)
  exact ⟨⟨i, hi⟩, le_of_lt (mem_iInter.mp hm j)⟩

private theorem hooks [Geometry] (n : ℕ) {K σ : ℝ} (hK : 1 ≤ K) (hs : 0 < σ) :
    ∃ N : ℕ, ∀
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {ι : Type} [Finite ι]
      {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S} {r : ι → ℂ → ℂ} {P : ι → Port S}
      {w : ℝ} {s : Set (Edge ι)},
      M.Realizes g p → M.Bounded n → Cloth.Bounded g K →
      s.ncard ≤ n → 0 < w → (∀ i, Sits w (r i) (p i) (P i)) → (∀ i, Buffered σ (r i)) →
      ∃ (κ : Type) (_ : Finite κ) (H : κ → Port S),
        Nat.card κ ≤ N ∧ Hooks P (seam p s) H ∧
          ∀ j, ∀ y ∈ ((H j).add 1).disk, ∃ x ∈ seam p s, tread p 1 y x < 1 := by
  obtain ⟨A, hA, ro⟩ := Geometry.room n hK
  have small : ∀ᶠ h in 𝓝[>] (0:ℝ), A*h < min σ 1 :=
    (continuous_const.mul continuous_id').continuousWithinAt
      (gt_mem_nhds (by simpa using lt_min hs zero_lt_one))
  obtain ⟨h, round, ah, hh⟩ := (ro.and (small.and self_mem_nhdsWithin)).exists
  rw [lt_min_iff] at ah
  have hh : 0 < h := hh
  obtain ⟨I, _, z, cover⟩ := edgeCover (show 0 < Real.exp (-1) ^ A * h / A by
    have : 0 < A := one_pos.trans_le hA
    positivity)
  refine ⟨n * Nat.card I, ?_⟩
  intro S _ _ _ ι _ M g p r P w s hp' hn hg card hw sit buffer
  have hp := hp'.toPresents
  let := hp.metric one_pos
  let f (j : s × I) := p j.1.val.1 (edge j.1.val.2 (z j.2))
  have inside (j) : f j ∈ seam p s := ⟨_, j.1.property, _, (z j.2).property, rfl⟩
  choose H center sound small big using fun j => fullCollar (round hp' hn hg rfl) (f j) zero_le_one
  refine ⟨_, inferInstance, H, ?_, ⟨?_, sound, ?_⟩,
    fun j _ hy => ⟨_, inside j, lt_of_le_of_lt (small j hy) ah.2⟩⟩
  · rw [Nat.card_prod, Nat.card_coe_set_eq]
    gcongr
  · rintro x ⟨e, he, t, ht, rfl⟩
    obtain ⟨i, hi⟩ := cover e.2 t ht
    refine ⟨(⟨e, he⟩, i), big _ ?_⟩
    exact (tread_step _ _ _ (edge_mem _ ht) (edge_mem _ (z i).property)).trans hi
  · intro j x hx
    refine mem_ocean.mpr fun k hk => ?_
    rw [(sit k).disk hw.le] at hk
    obtain ⟨v, hv, rfl⟩ := hk
    have span := (closedBall_subset_closedBall ah.1.le).trans (buffer k v hv)
    obtain ⟨u, hu, eq⟩ := hp.lift_closedBall one_pos span ah.2 (small j hx)
    exact hp.notMem_seam s k (span hu) (eq.symm ▸ inside j)

private theorem nearby [PureSpace ℝ]
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {ι : Type} {M : Mesh ι} {p : ι → ℂ → S} {r : ι → ℂ → ℂ} {P : ι → Port S}
    {D : ℝ} (hp : M.Presents p) (here : Here.{0} M p r P D)
    {X : Type u} [MetricSpace X] {a : X} {f : ι → ℂ → X} {L : ℝ≥0}
    (lip : FaceLip L f) (fit : M.Fits f)
    {u : S → ℝ} (hu : Filled P (fun i => dist a (f i (r i 0))) u)
    {i : ι} {z : ℂ} (hz : z ∈ patch) (hi : dist (f i z) a ≤ L)
    {y} (hy : tread p 1 y (p i z) < 1) :
    u y ≤ (D + 2) * L := by
  let v k := dist a ∘ f k
  have lv : FaceLip L v := fun k => by
    simpa using (LipschitzWith.dist_right a).comp_lipschitzOnWith (lip k)
  obtain ⟨g, e⟩ := hp.desc (fit.comp (dist a))
  obtain ⟨j, w, hw, rfl⟩ := hp.surj y
  have gv : FaceLip L (fun k => g ∘ p k) := lv.congr fun k => (e k).symm
  have tail := (gv.dist_le_tread hy).trans
    (mul_le_of_le_one_right L.coe_nonneg hy.le)
  rw [show g (p j w) = v j w from e j hw, show g (p i z) = v i z from e i hz] at tail
  have start := here lv (fit.comp (dist a)) hu j w hw
  have fin : v i z ≤ L := (dist_comm ..).trans_le hi
  rw [Real.dist_eq, abs_le] at start tail
  linarith only [start.2, tail.2, fin]

theorem GluingData.of_prerequisites [Geometry] [FieldRecovery.Tracking.{u}] [FieldRecovery.Tracking.{0}]
    [Stitching] [Gluing.{u}] [Fresh] [Anchor.{u}] : GluingData.{u} := by
  have := Fresh.pure
  intro n K ρ σ hK hd hs
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  obtain ⟨C, pos, glue⟩ := Gluing.estimate.{u} n hk hs hd
  obtain ⟨A, pa, tr⟩ := tracks.{u} n hk hd
  obtain ⟨D, pd, tr₀⟩ := tracks.{0} n hk hd
  obtain ⟨m, hooks⟩ := hooks n hk hs
  let B : ℝ := 2 * (2 * A) * (m * (2 * Real.pi * (D + 2)))
  have pk := one_pos.trans_le hk
  refine ⟨max C B * (K:ℝ)^2, mul_pos (pos.trans_le (le_max_left ..)) (by positivity), ?_⟩
  intro ι _ S _ _ _ T _ _ _ X _ _ _ _ _ _ _ M N g p q r P Q w R L h f a
    hp' hq' neg val val' hg card hw sit sit' pud pad aspect hf fit fit' near b
  let L' := L*h*K
  have lip : FaceLip L' f := hf.faceLip aspect
  have nbd e (he : M.twin e ≠ N.twin e) t (ht : t ∈ Icc (0:ℝ) 1) :
      dist (f e.1 (edge e.2 t)) a ≤ L' :=
    (near e he t ht).trans_eq (by dsimp [L']; ring)
  suffices |fee P b - fee Q b| ≤ max C B * (L':ℝ)^2 from
    this.trans_eq (by dsimp [L']; ring)
  rcases pad with wide|buffer
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
    exact glue hp' hq' neg val val' hg
      (fun i => (sit i).restrict wide) (fun i => (sit' i).restrict wide)
      pud lip fit fit' card
      (fun e he => (nbd e he _ (by constructor <;> norm_num)).trans
        (le_mul_of_one_le_left L'.coe_nonneg hk))
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))
  obtain ⟨κ, _, H, few, hook, close⟩ := hooks hp' val hg card hw sit buffer
  have hp := hp'.toPresents
  have hq := hq'.toPresents
  have := hp.compact
  have := hq.compact
  have rigP := rig hp hw sit
  obtain ⟨e, cross, hol⟩ := Stitching.off hp' hq' neg
  have pass := cross.passage hp hq hw.le sit sit'
    (hp.isCompact_seam _).isClosed.isOpen_compl hol
  apply (Anchor.bound rigP.legal (rig hq hw sit').legal rigP.loaded pass _
    (show 0 ≤ 2 * (A * L') by positivity)
    (fun _ _ _ => discrepancy rigP cross (tr hp' val hg hw.le sit pud)
      (tr hq' val' hg hw.le sit' pud) lip fit fit')
    (a := a) (H := H) (by rw [compl_compl]; exact hook)
    (B := (D + 2) * L') _).trans
  · calc
      _ ≤ (2 * (2 * (A * L'))) * (m * (2 * Real.pi * ((D + 2) * L'))) := by gcongr
      _ = _ := by dsimp [B]; ring
  · filter_upwards [Ioc_mem_nhdsGT hw] with s hs i z
    obtain ⟨hz, eq⟩ := (sit i).rimPoint hs.2 z
    have hx := cross.all i hz
    rw [eq, ((sit' i).rimPoint hs.2 z).2]
    exact ⟨hx, cross.move i (interior_subset hz) hx⟩
  · intro u hu j y hy
    obtain ⟨_, ⟨v, hv, t, ht, rfl⟩, near'⟩ := close j y hy
    exact nearby hp (tr₀ hp' val hg hw.le sit pud) lip fit hu
      (edge_mem _ ht) (nbd v hv t ht) near'

theorem HolePlacement.of_prerequisites [Stitching] [Charge.{u}] : HolePlacement.{u} where
  sits := ⟨by rintro ⟨_, h⟩; exact ⟨h.sound, h.here⟩, fun h => sits_of_here h.1 h.2⟩
  profile h hw := ⟨h.center, h.zero, h.disk hw⟩
  peel := by
    intro S _ _ _ ι _ M g p P hp h
    suffices ∀ᶠ w in 𝓝[>] (0:ℝ), ∀ i, ∃ r, Sits w r (p i) (P i) by
      obtain ⟨w, hw', hw⟩ := (this.and self_mem_nhdsWithin).exists
      exact ⟨w, hw, Classical.skolem.mp hw'⟩
    refine eventually_all.mpr fun i => ?_
    have ev := (h i).1.buffer
      (hp.toPresents.isOpen_image i isOpen_interior interior_subset) (h i).2
    exact (ev.filter_mono nhdsWithin_le_nhds).mono fun _ h => sits_of_here h.1 h.2
  narrow hw h :=
    eventually_all.mpr fun i => (eventually_mem_set.mpr (Ioc_mem_nhdsGT (hw i))).mono
      (fun _ hs => (h i).restrict hs.2)
  fixed := by
    intro ι _ S _ _ _ T _ _ _ X _ _ _ _ _ _ _ M g p q r P Q w hp' hq' hw hs ht b
    have hp := hp'.toPresents
    have hq := hq'.toPresents
    have := hp.compact
    have := hq.compact
    obtain ⟨e, cross, hol⟩ := Stitching.off hp' hq' rfl
    have off (x) : x ∈ (seam p (lacing M M))ᶜ := by rintro ⟨_, h, _⟩; exact h rfl
    have hr := reads (k := id) hp hq hw hs ht (fun x => hol x (off x))
      fun i _ hz => cross.move i hz (off _)
    simpa using (Charge.for_fee (rig hq hw ht).legal X).pull (rig hp hw hs).legal
      hr (d := 1) (by simp) b
  placed i K ha := by
    have k : 0 < (K:ℝ) := by exact_mod_cast one_pos.trans_le ha.one_le
    intro d r
    refine ⟨fun h z hz => h ?_, fun h x hx z hz => h x hx ?_⟩ <;>
      exact (ha.upper i z _).trans ((le_div_iff₀' k).mp hz)
  lens_inner A c hA hc := by
    have ap := one_pos.trans_le hA
    let t := min (c / A) 1
    have tp : 0 < t := lt_min (by positivity) one_pos
    refine ⟨t ^ A * 1 / A, by positivity, ?_⟩
    intro S _ _ ι M p i w b r P hp m hw hs hl big
    apply hs.pudgy_of_inner hp hw (by positivity)
    intro z hz hz'
    apply image_mono (closedBall_subset_closedBall
      ((mul_le_mul_of_nonneg_right (min_le_left ..) hl.scale.le).trans big))
    refine hl.inner t tp (min_le_right ..) ?_
    change dist _ P.center ≤ _
    rw [hs.center, m]
    exact (tread_step _ _ _ hz' hs.zero).trans hz
  lens_buffer A δ hA hd := by
    have ap := one_pos.trans_le hA
    have ip : 0 < 1/A := by positivity
    obtain ⟨σ, sp, sl⟩ := exists_between (lt_min one_pos (half_pos hd))
    rw [lt_min_iff] at sl
    have cov : ∀ᶠ c in 𝓝[>] (0:ℝ), A * 1 * (A*c) ^ (1/A) < σ := by
      have cont := (continuous_const (y := A*1)).mul
        ((continuous_const (y := A).mul (continuous_id' (X := ℝ))).rpow_const
          (fun _ => Or.inr ip.le))
      exact cont.continuousWithinAt (gt_mem_nhds (by simpa [-one_div, Real.zero_rpow ip.ne']))
    refine ⟨σ, sp, ?_⟩
    filter_upwards [cov, Ioc_mem_nhdsGT ip] with c cs hc
    intro S _ _ ι M p i w b r P hp m hw hs hl small center z hz
    have near : p i z ∈ closedBall P.center σ := by
      have hz' : p i z ∈ P.disk := (hs.disk hw).symm ▸ mem_image_of_mem _ hz
      refine closedBall_subset_closedBall cs.le
        (hl.outer _ (mul_pos ap hc.1) ((le_div_iff₀' ap).mp hc.2) ?_)
      exact image_mono (closedBall_subset_closedBall small) hz'
    rw [hs.center, mem_closedBall', m] at near
    have bnd := (closedBall_subset_closedBall (by linarith only [sl.2, hd] : σ ≤ δ)).trans center
    obtain ⟨z', hz', eq⟩ := hp.lift_closedBall one_pos bnd sl.1 near
    have hz_near : dist z (r 0) ≤ σ :=
      hp.injOn i (bnd hz') (hs.inner_subset hw hz) eq ▸ hz'
    intro y hy
    exact center (((dist_triangle _ z _).trans (add_le_add (mem_closedBall.mp hy) hz_near)).trans
      (by linarith only [sl.2]))

/-! ## Anchoring: flux argument -/
section

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {ι κ : Type} {P : ι → Port S} {s : Set S} {H : κ → Port S}

-- One extra disk, at 'none'.
private def plus (P : ι → Port S) (h : Port S) : Option ι → Port S :=
  fun i => i.elim h P

private def spike : Option ι → ℝ := fun i => i.elim 1 (fun _ => 0)

private theorem Hooks.gap (hh : Hooks P s H) (j : κ) (i : ι) :
    Disjoint ((H j).add 1).disk (P i).disk :=
  disjoint_left.mpr fun _ hx => mem_ocean.mp (hh.clear j hx) i

private theorem Hooks.legal (hh : Hooks P s H) (hp : Legal P) (j : κ) :
    Legal (plus P (H j)) where
  sound
    | none => (hh.sound j).base zero_le_one
    | some i => hp.sound i
  disjoint := by
    have g := fun i => (hh.gap j i).mono_left ((H j).disk_subset_add zero_le_one)
    rintro (_|i) (_|k) ne
    · exact False.elim (ne rfl)
    · exact g k
    · exact (g i).symm
    · exact hp.disjoint (fun e => ne (congrArg some e))

private theorem plus_bay (ld : Loaded P) (h : Port S) (x) :
    x ∈ bay (plus P h) := by
  obtain ⟨i, hi⟩ := ld x
  exact ⟨some i, hi⟩

variable [IsSurface S] [CompactSpace S] [Fintype ι]

private theorem warm (hp : Legal P) {d : ι → ℝ} {u : S → ℝ}
    (hu : Filled P d u) (hd : ∀ i, 0 ≤ d i) (x) (hx : x ∈ bay P) :
    0 ≤ u x := by
  simpa using hu.compare hp hu hu (fun i => by simpa using hd i) x hx

/-- Reciprocity controls the priceProxy = weighted flux, against
the spike (which will give us a barrier). -/
private theorem against [Fresh] (hp : Legal P) (ld : Loaded P)
    (hh : Hooks P s H) (j : κ)
    {d : ι → ℝ} {u : S → ℝ} (hu : Filled P d u) (hd : ∀ i, 0 ≤ d i)
    {B : ℝ} (hb : ∀ y ∈ ((H j).add 1).disk, u y ≤ B) :
    ∑ i, d i * influx (plus P (H j)) spike (some i) ≤ 2 * Real.pi * B := by
  let P' := plus P (H j)
  let d' (i : Option ι) := i.elim 0 d
  have hp' : Legal P' := hh.legal hp j
  have wheel := Fresh.scalar hp'
  have eq := wheel.reciprocity d' spike
  simp [tsum_fintype, Fintype.sum_option, d', spike] at eq
  refine eq.trans_le ?_
  have := Fresh.pure
  obtain ⟨v, hv⟩ := (PureSpace.rates hp').solve d'
  have nonneg (i) : 0 ≤ d' i := by cases i; exact le_rfl; exact hd _
  have below (x) : v x ≤ u x := by
    have sub : ocean P' ⊆ ocean P := fun _ hy =>
      mem_ocean.mpr fun i => mem_ocean.mp hy (some i)
    apply sub_nonpos.mp
    refine (hv.weakHarmonic.sub (hu.weakHarmonic.mono sub)).sh.le_ocean hp'
      (hv.continuous.sub hu.continuous) (fun i y hy => sub_nonpos.mpr ?_) x (plus_bay ld _ _)
    rw [hv.eq i hy]
    cases i with
    | none => exact warm hp hu hd y (ld y)
    | some i => exact (hu.eq i hy).ge
  have wide : Width P' none 1 := by
    refine ⟨one_pos, hh.sound j, ?_⟩
    rintro (_|i) ne
    · exact False.elim (ne rfl)
    exact (hh.gap j i).mono_left (Port.core_subset_disk _)
  refine (le_abs_self _).trans ((wheel.bound hv wide (M := B) ?_).trans_eq (div_one _))
  intro z
  let x := (H j).read 1 z
  change |0 - v x| ≤ B
  rw [zero_sub, abs_neg, abs_of_nonneg (warm hp' hv nonneg x (plus_bay ld _ _))]
  exact (below x).trans (hb x ((H j).read_mem 1 z))

variable [Fintype κ]

private theorem cover_barrier (hp : Legal P) (ld : Loaded P)
    (hh : Hooks P s H) {r : κ → S → ℝ}
    (hr : ∀ j, Filled (plus P (H j)) spike (r j)) :
    let v (x) := ∑ j, r j x
    (∀ x, 0 ≤ v x) ∧
    WeakHarmonic v (ocean P ∩ {x | v x < 1/2}) ∧
    ∀ x ∈ s, 1/2 < v x := by
  intro v
  let t := ocean P ∩ {x | v x < 1/2}
  have nn (j) (x) : 0 ≤ r j x :=
    warm (hh.legal hp j) (hr j)
      (fun i => by cases i; exact zero_le_one; exact le_rfl)
      x (plus_bay ld _ x)
  have high (x j) (hx : x ∈ (H j).disk) : 1/2 < v x := by
    apply (show (1/2:ℝ) < 1 by norm_num).trans_le
    have h : r j x = 1 := (hr j).eq none hx
    rw [← h]
    exact Finset.single_le_sum (f := fun i => r i x) (fun i _ => nn i x) (Finset.mem_univ j)
  refine ⟨fun x => Finset.sum_nonneg fun j _ => nn j x, ?_,
    fun x hx => (hh.cover x hx).elim (high x)⟩
  have clear (j) : t ⊆ ocean (plus P (H j)) := by
    intro x hx
    refine mem_ocean.mpr ?_
    rintro (_|i)
    · exact fun h => (high x j h).not_gt hx.2
    · exact mem_ocean.mp hx.1 i
  suffices ∀ I : Finset κ, WeakHarmonic (fun x => ∑ j ∈ I, r j x) t from this _
  classical
  intro I
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact WeakHarmonic.const _
  | @insert j I hj ih =>
      simp only [Finset.sum_insert hj]
      exact ((hr j).weakHarmonic.mono (clear j)).add ih
end

private theorem wide
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hp : Legal P) (i : ι) :
    ∀ᶠ w in 𝓝[>] (0:ℝ), Width P i w := by
  obtain ⟨r, hr, h⟩ := hp.buffer
  filter_upwards [Ioc_mem_nhdsGT hr] with w hw
  exact (h.width hr i).mono hw.1 hw.2

-- Adapts the final calculation of 'reciprocity' (with a
-- multiple-anchor barrier here, not single spike).
theorem Anchor.of_prerequisites [Charge.{u}] [CollarFlux.{u}] [Fresh] : Anchor.{u} := by
  constructor
  intro S _ _ _ _ T _ _ _ _ ι κ _ _ X _ _ _ _ _ _ _
    P Q U e hp hq ld pass read a x E B hE cmp H hh bd
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let := Fresh.pure
  obtain ⟨u, hu⟩ := (PureSpace.rates hp).solve (fun i => dist a (x i))
  choose r hr using fun j => (PureSpace.rates (hh.legal hp j)).solve spike
  let slope i j := influx (plus P (H j)) spike (some i)
  have bound : ∑ i, dist a (x i) * ∑ j, slope i j ≤ Nat.card κ * (2 * Real.pi * B) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Nat.card_eq_fintype_card]
    simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
      against hp ld hh j hu (fun _ => dist_nonneg) (bd u hu j))
  have pp := Charge.for_fee hp X
  have pq := Charge.for_fee hq X
  rw [← sub_zero (fee P x), ← pp.const a, ← sub_zero (fee Q x), ← pq.const a]
  apply pp.compare hq
  intro t ht
  obtain ⟨f, hf⟩ := (PureSpace.rates hp).solve (slide (fun _ => a) x t)
  obtain ⟨g, hg⟩ := (PureSpace.rates hq).solve (slide (fun _ => a) x t)
  refine ⟨f, g, hf, hg, ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound
    (show 0 ≤ 2 * E by positivity)) (sub_nonneg.mpr ht.2.le))
  rw [tsum_fintype, tsum_fintype, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  -- Compare this pair of fluxes via the common barrier
  have hw : ∀ᶠ w in 𝓝[>] (0:ℝ), ∀ j, Width (plus P (H j)) (some i) w :=
    eventually_all.mpr fun j => wide (hh.legal hp j) _
  obtain ⟨w, rd, hP, hQ, hw⟩ := (read.and ((wide hp i).and ((wide hq i).and hw))).exists
  refine (CollarFlux.rim_flux hp hq hf hg hP hQ rfl (x i)).trans ?_
  let v (x) := ∑ j, r j x
  have cv : Continuous v := continuous_finsetSum _ fun j _ => (hr j).continuous
  obtain ⟨nn, harm, high⟩ := cover_barrier hp ld hh hr
  have passB := passage_bound hp ld pass hf hg cv harm (fun _ x _ => nn x) high hE
    (cmp t f g hf hg)
  have cp := hP.sound.continuous_read
  have cq := hQ.sound.continuous_read
  have pos := hP.pos
  apply le_trans (mul_le_mul_of_nonneg_left (integral_mono
    (loop_integrable ((hf.continuous.comp cp).dist (hg.continuous.comp cq)))
    (loop_integrable (continuous_const (y := 2 * E) |>.mul (cv.comp cp)))
    (fun z => by
      simpa only [Pi.mul_apply, Function.comp_apply, (rd i z).2] using passB _ (rd i z).1)) (by positivity))
  have fj (j) : slope i j = 2 * Real.pi / w *
      ∫ z, r j ((P i).read w z) ∂OAI.Analysis.Harmonic.circleMeasure := by
    simpa [plus, spike] using CollarFlux.rim_influx.{u} (hh.legal hp j) (hr j) (hw j)
  have tot : ∑ j, slope i j = 2 * Real.pi / w *
      ∫ z, v ((P i).read w z) ∂OAI.Analysis.Harmonic.circleMeasure := by
    unfold v
    rw [integral_finsetSum, Finset.mul_sum]
    · exact Finset.sum_congr rfl fun j _ => fj j
    · exact fun j _ => loop_integrable ((hr j).continuous.comp cp)
  have eq : dist (slide (fun _ => a) x t i) (x i) = (1 - t) * dist a (x i) := by
    simp [slide, step, Set.projIcc_of_mem _ (Set.Ico_subset_Icc_self ht)]
  simp only [Pi.mul_apply, Function.comp_apply, eq, integral_const_mul, tot]
  exact le_of_eq (by ring)
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
