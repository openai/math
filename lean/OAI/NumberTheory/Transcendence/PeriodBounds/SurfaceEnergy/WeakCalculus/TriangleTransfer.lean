module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.SeamRemoval
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Triangle
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoordinateCharts

/-!
# From planar QC back to the triangles

`Shiny` charts have conformal differential relative to the face metrics
on a good open, with the complement removable for biholomorphisms.
We construct them by applying the planar solver in charts with suitably
piecewise affine transition to individual faces. This gives the atlas
we need; we then show that conformity on individual faces determines
the surface conformal structure, and obtain the quantitative results.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus

open Set Filter MeasureTheory Topology

open MetricMesh SurfaceMetric
open scoped Manifold ContDiff

local notation "IP" => interior patch

variable {S T ι κ : Type} [TopologicalSpace S] [TopologicalSpace T]
  {M : Mesh ι} {p : ι → ℂ → S} {g : Cloth ι} {K J : ℝ}
  {e : OpenPartialHomeomorph ℂ S} {i : ι} {z b : ℂ} {L : Op}

/-! ## Face and chart coframes -/

-- As in MeshCosts.Axle (flip, sign calc), here on Mesh.
@[expose] def orient (M : Mesh ι) (i : ι) : Op :=
  if M.neg i then Complex.conjCLE else (1 : Op)

lemma orient_det : (orient M i).det = M.sign i := by
  unfold orient Mesh.sign
  split
  · exact Complex.det_conjAe
  · exact Op.det_one

lemma orient_norm (v : ℂ) : ‖orient M i v‖ = ‖v‖ := by
  unfold orient
  split
  · exact Complex.norm_conj _
  · rfl

lemma orient_stretch : Stretch 1 (orient M i) :=
  Warm.one.stretch.congr orient_norm

lemma sign_ne : M.sign i ≠ 0 := orient_det ▸ orient_stretch.ne

@[expose] def facing (M : Mesh ι) (g : Cloth ι) (i : ι) (z : ℂ) : Op :=
  orient M i * g i z

lemma facing_det : (facing M g i z).det = M.sign i * (g i z).det := by
  rw [facing, Op.det_mul, orient_det]

lemma facing_norm (v : ℂ) : ‖facing M g i z v‖ = ‖g i z v‖ :=
  orient_norm _

lemma facing_apply (v : ℂ) :
    facing M g i z v = if M.neg i then star (g i z v) else g i z v := by
  unfold facing orient
  split <;> rfl

lemma facing_ne (hg : Cloth.Smooth g) (hz : z ∈ patch) :
    (facing M g i z).det ≠ 0 := by
  rw [facing_det]
  exact mul_ne_zero sign_ne (hg.pos _ _ hz).ne'

lemma facing_stretch (hg : Cloth.Smooth g) (hb : Cloth.Bounded g K) (hz : z ∈ patch) :
    Stretch K (facing M g i z) :=
  (show Warm K (g i z) from ⟨hg.pos _ _ hz, hb _ _ hz⟩).stretch.congr facing_norm

lemma facing_smooth (hg : Cloth.Smooth g) (hz : z ∈ IP) :
    ContDiffAt ℝ ∞ (facing M g i) z :=
  contDiffAt_const.mul ((hg.contDiff i).contDiffAt (mem_interior_iff_mem_nhds.mp hz))

lemma det_cont (hg : Cloth.Smooth g) (i : ι) :
    ContinuousOn (fun z => (g i z).det) patch :=
  ContinuousLinearMap.continuous_det.comp_continuousOn (hg.contDiff i).continuousOn

lemma bound_cloth [Finite ι] (hg : Cloth.Smooth g) : ∃ K ≥ (1:ℝ), Cloth.Bounded g K := by
  have h : IsCompact (⋃ i, (fun z => ‖g i z‖^2 / (g i z).det) '' patch) :=
    isCompact_iUnion fun i => isCompact_patch.image_of_continuousOn
      (((hg.contDiff i).continuousOn.norm.pow 2).div (det_cont hg i)
        (fun z hz => (hg.pos i z hz).ne'))
  obtain ⟨K, hb⟩ := h.bddAbove
  exact ⟨max 1 K, le_max_left .., fun i z hz => (div_le_iff₀ (hg.pos i z hz)).mp
    ((hb (mem_iUnion.mpr ⟨i, z, hz, rfl⟩)).trans (le_max_right ..))⟩

@[expose] def run (L : Op) (z b w : ℂ) := b + L (w-z)

lemma run_self : run L z b z = b := by simp [run]

lemma run_smooth : ContDiff ℝ ∞ (run L z b) := by unfold run; fun_prop

lemma run_d (w : ℂ) : HasFDerivAt (run L z b) L w := by
  exact ((L.hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const z)).const_add b)

lemma Branch.eq (h : Branch p e z i b L) : e z = p i b := by
  simpa using h.2.self_of_nhds

lemma Branch.near (h : Branch p e z i b L) :
    ∀ᶠ w in 𝓝 z, run L z b w ∈ IP :=
  run_smooth.continuous.continuousAt (isOpen_interior.mem_nhds (by rw [run_self]; exact h.1))

lemma Branch.rebase (h : Branch p e z i b L) :
    ∀ᶠ w in 𝓝 z, Branch p e w i (run L z b w) L := by
  filter_upwards [h.near, h.2.eventually_nhds] with w hw he
  refine ⟨hw, he.mono fun x hx => hx.trans (congrArg (p i) ?_)⟩
  unfold run
  simp only [map_sub]
  abel

lemma Branch.uniq (hp : M.Presents p) {j : ι} {b' : ℂ} {L' : Op}
    (h : Branch p e z i b L) (k : Branch p e z j b' L') :
    i = j ∧ b = b' ∧ L = L' := by
  obtain ⟨rfl, rfl⟩ := hp.eq_of_mem_interior h.1 (interior_subset k.1)
    (h.eq.symm.trans k.eq)
  have he : run L z b =ᶠ[𝓝 z] run L' z b := by
    filter_upwards [h.near, k.near, h.2, k.2] with x a a' c c'
    exact hp.injOn _ a a' (c.symm.trans c')
  exact ⟨rfl, rfl, (run_d z).unique ((run_d z).congr_of_eventuallyEq he)⟩

/-- The pulled-back frame, well-defined at every branch point. -/
def frame (M : Mesh ι) (p : ι → ℂ → S) (g : Cloth ι)
    (e : OpenPartialHomeomorph ℂ S) (z : ℂ) : Op :=
  Classical.epsilon fun A => ∃ i b L, Branch p e z i b L ∧ A = facing M g i b * L

lemma Branch.frame_eq (hp : M.Presents p) (h : Branch p e z i b L) :
    frame M p g e z = facing M g i b * L := by
  obtain ⟨j, b', L', k, eq⟩ : ∃ j b' L', Branch p e z j b' L' ∧
      frame M p g e z = facing M g j b' * L' :=
    Classical.epsilon_spec (p := fun A =>
      ∃ j b' L', Branch p e z j b' L' ∧ A = facing M g j b' * L') ⟨_, _, _, _, h, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ := h.uniq hp k
  exact eq

@[expose] def good (M : Mesh ι) (p : ι → ℂ → S) (J : ℝ)
    (e : OpenPartialHomeomorph ℂ S) : Set ℂ :=
  {z ∈ e.source | ReferenceAt M p J e z}

@[expose] def PuiseuxBounds (M : Mesh ι) (p : ι → ℂ → S) (J : ℝ)
    (e : OpenPartialHomeomorph ℂ S) : Prop :=
  Lines (e.source \ good M p J e)

lemma loom (h : Reference M p J e) : PuiseuxBounds M p J e :=
  h.lines.mono fun _ hx => ⟨hx.1, fun k => hx.2 ⟨hx.1, k⟩⟩

lemma ref_iff :
    ReferenceAt M p J e z ↔
      ∃ i b L, Branch p e z i b L ∧ 0 < M.sign i * L.det ∧ Stretch J L := by
  constructor
  · rintro ⟨i, b, hb, L, pos, le, h⟩
    exact ⟨i, b, L, ⟨hb, h⟩, pos, (mul_ne_zero_iff.mp pos.ne').2, le⟩
  · rintro ⟨i, b, L, h, pos, s⟩
    exact ⟨i, b, h.1, L, pos, s.le, h.2⟩

lemma good_op : IsOpen (good M p J e) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  obtain ⟨i, b, L, h, pos, s⟩ := ref_iff.mp hz.2
  filter_upwards [e.open_source.mem_nhds hz.1, h.rebase] with _ hx hx'
  exact ⟨hx, ref_iff.mpr ⟨_, _, _, hx', pos, s⟩⟩

lemma frameLot (hp : M.Presents p) (hg : Cloth.Smooth g) (hb : Cloth.Bounded g K) :
    BoundedDistortionField (K * J) (frame M p g e) (good M p J e) where
  op := good_op
  smooth {z} hz := by
    obtain ⟨i, b, L, h, -⟩ := ref_iff.mp hz.2
    have hf : ContDiffAt ℝ ∞ (facing M g i ∘ run L z b) z :=
      (facing_smooth hg (by rw [run_self]; exact h.1)).comp z run_smooth.contDiffAt
    exact (hf.mul (contDiffAt_const (c := L))).congr_of_eventuallyEq
      (h.rebase.mono fun _ hx => hx.frame_eq hp)
  warm {z} hz := by
    obtain ⟨i, b, L, h, pos, s⟩ := ref_iff.mp hz.2
    rw [h.frame_eq hp]
    refine ((facing_stretch hg hb (interior_subset h.1)).mul s).warm ?_
    rw [Op.det_mul, facing_det, mul_right_comm]
    exact mul_pos pos (hg.pos _ _ (interior_subset h.1))

lemma PuiseuxBounds.ae (he : PuiseuxBounds M p J e) :
    ∀ᵐ z ∂volume.restrict e.source, z ∈ good M p J e := by
  rw [ae_iff, Measure.restrict_apply' e.open_source.measurableSet, inter_comm]
  exact lines_null he

lemma PuiseuxBounds.pulls (he : PuiseuxBounds M p J e) (hp : M.Presents p)
    (hg : Cloth.Smooth g) (hb : Cloth.Bounded g K) :
    Pulls g p e (frame M p g e) := by
  filter_upwards [he.ae] with z hz
  obtain ⟨i, b, L, h, -⟩ := ref_iff.mp hz.2
  refine ⟨((frameLot hp hg hb).warm hz).pos, ⟨_, _, _, h⟩, fun j c A hc v => ?_⟩
  rw [hc.frame_eq hp]
  exact facing_norm _

lemma PuiseuxBounds.elliptic (he : PuiseuxBounds M p J e) (hp : M.Presents p)
    (hg : Cloth.Smooth g) (hb : Cloth.Bounded g K) :
    Elliptic g p e (K * J) :=
  ⟨_, he.pulls hp hg hb, he.ae.mono fun _ hz => ((frameLot hp hg hb).warm hz).le⟩

lemma cloth_bound [T2Space S] [Finite ι] (hp : M.Presents p) (hg : Cloth.Smooth g)
    (cover : ∀ x, ∃ e, PuiseuxBounds M p J e ∧ x ∈ e.target ∧ Elliptic g p e K) :
    Cloth.Bounded g (K * J) := by
  intro i b hb
  by_contra! bad
  have bad' : ∀ᶠ z in 𝓝[patch] b, K * J * (g i z).det < ‖g i z‖^2 :=
    (continuousWithinAt_const.mul (det_cont hg i b hb)).eventually_lt
      (((hg.contDiff i).continuousOn b hb).norm.pow 2) bad
  obtain ⟨W, op, bw, hW⟩ := mem_nhdsWithin.mp bad'
  obtain ⟨y, wy, hy⟩ := mem_closure_iff.mp (closure_interior_patch.symm ▸ hb) W op bw
  obtain ⟨e, hl, hye, G, pull, k⟩ := cover (p i y)
  have f : ∃ᵐ x ∂volume.restrict e.source, e x ∈ p i '' (W ∩ IP) := by
    rw [frequently_ae_iff, Measure.restrict_apply' e.open_source.measurableSet, inter_comm]
    exact ((e.isOpen_inter_preimage (hp.isOpen_image i (op.inter isOpen_interior)
      (inter_subset_right.trans interior_subset))).measure_pos _
        ⟨_, e.map_target hye, y, ⟨wy, hy⟩, (e.right_inv hye).symm⟩).ne'
  obtain ⟨x, ⟨c, hc, eq⟩, hx, ⟨pos, -, n⟩, le⟩ :=
    (f.and_eventually (hl.ae.and (pull.and k))).exists
  obtain ⟨j, d, L, br, -, s⟩ := ref_iff.mp hx.2
  obtain ⟨rfl, rfl⟩ := hp.eq_of_mem_interior hc.2 (interior_subset br.1) (eq.trans br.eq)
  have st : Stretch K (g i c * L) :=
    (show Warm K (G x) from ⟨pos, le⟩).stretch.congr fun v => (n _ _ _ br v).symm
  have t := st.mul s.inv
  rw [mul_assoc, Op.mul_inverse_self s.ne, mul_one] at t
  exact (t.warm (hg.pos _ _ (interior_subset hc.2))).le.not_gt
    (hW ⟨hc.1, interior_subset hc.2⟩)

theorem Twist.of_prerequisites : Twist where
  bounded := bound_cloth
  toCharts hp hg _ _ _ _ hb he := (loom he).elliptic hp hg hb
  ofCover hp hg _ _ _ _ cover :=
    cloth_bound hp hg fun x => (cover x).imp fun _ h => ⟨loom h.1, h.2⟩

/-! ## Making charts -/

structure Shiny (M : Mesh ι) (p : ι → ℂ → S) (g : Cloth ι)
    (c : OpenPartialHomeomorph ℂ S) (U : Set ℂ) : Prop where
  clear : Clear c.source U
  face : ∀ x ∈ U, ∃ i, ∃ b ∈ IP, p i b = c x ∧
    Coat (facing M g i b) (c.symm ∘ p i) b

variable {φ : ℂ ≃ₜ ℂ} {C α : ℝ}

lemma flat_source : (flat e φ).source = φ '' e.source := by
  simpa [flat] using (φ.image_eq_preimage_symm e.source).symm

lemma flat_target : (flat e φ).target = e.target := by simp [flat]

lemma flat_apply : ⇑(flat e φ) = e ∘ φ.symm := rfl
lemma flat_inv : ⇑(flat e φ).symm = φ ∘ e.symm := rfl

lemma run_right (h : L.det ≠ 0) (x : ℂ) :
    run L z b (run L.inverse b z x) = x := by
  simp [run, (Op.isInvertible h).self_apply_inverse]

lemma Branch.germ (h : Branch p e z i b L) (hz : z ∈ e.source) (hd : L.det ≠ 0) :
    e.symm ∘ p i =ᶠ[𝓝 b] run L.inverse b z := by
  have ht : Tendsto (run L.inverse b z) (𝓝 b) (𝓝 z) := by
    simpa only [run_self] using
      (run_smooth (L := L.inverse) (z := b) (b := z)).continuous.tendsto b
  filter_upwards [ht.eventually h.2, ht.eventually (e.eventually_left_inverse hz)]
    with x hx hx'
  change _ = p i (run L z b _) at hx
  rw [run_right hd] at hx
  rw [Function.comp_apply, ← hx, hx']

lemma Branch.coat (hp : M.Presents p) (hg : Cloth.Smooth g) (h : Branch p e z i b L)
    (hz : z ∈ e.source) (hd : L.det ≠ 0)
    (hc : Coat (frame M p g e z) φ z) :
    Coat (facing M g i b) ((flat e φ).symm ∘ p i) b := by
  refine Coat.congr ?_ (show _ =ᶠ[𝓝 b] φ ∘ run L.inverse b z from
    (h.germ hz hd).fun_comp φ)
  refine ⟨facing_ne hg (interior_subset h.1),
    (show ContDiffAt ℝ ∞ φ (run L.inverse b z b) by rw [run_self]; exact hc.smooth).comp b
      run_smooth.contDiffAt, ?_⟩
  rw [fderiv_comp b (by rw [run_self]; exact hc.diff) (run_d b).differentiableAt,
    (run_d b).fderiv, run_self]
  have t := hc.tint.mul_right L.inverse
  rw [h.frame_eq hp, mul_assoc, Op.mul_inverse_self hd, mul_one] at t
  exact t

structure FlattenedChart (M : Mesh ι) (p : ι → ℂ → S) (g : Cloth ι)
    (e : OpenPartialHomeomorph ℂ S) (φ : ℂ ≃ₜ ℂ) (J : ℝ) : Prop where
  shiny : Shiny M p g (flat e φ) (φ '' good M p J e)
  pulls : Pulls g p e (frame M p g e)
  transfers : Transfers e.source (frame M p g e) φ
  null_iff : ∀ s ⊆ e.source, volume (φ '' s) = 0 ↔ volume s = 0

lemma press (hK : 1 ≤ K) (hJ : 1 ≤ J) (hC : 0 < C) (hα : 0 < α)
    (hm : Mill (K * J) C α)
    (hp : M.Presents p) (hg : Cloth.Smooth g) (hb : Cloth.Bounded g K)
    (he : PuiseuxBounds M p J e) :
    ∃ φ, Ratio C α φ ∧ FlattenedChart M p g e φ J := by
  have lot := frameLot (J := J) (e := e) hp hg hb
  obtain ⟨φ, hr, hc⟩ := hm lot
  have hl := lot.layer (one_le_mul_of_one_le_of_one_le hK hJ)
    hC hα hr hc e.open_source (fun _ hx => hx.1) he
  refine ⟨φ, hr, ⟨?_, ?_⟩, he.pulls hp hg hb, hl.transfers (fun z hz => (hc z hz).tint),
    fun _ sub => hl.null_iff sub⟩
  · rw [flat_source]; exact hl.clear
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, b, L, h, -, s⟩ := ref_iff.mp hz.2
    exact ⟨i, b, h.1, by rw [flat_apply, Function.comp_apply, φ.symm_apply_apply, h.eq],
      h.coat hp hg hz.1 s.ne (hc z hz)⟩

lemma PuiseuxBounds.pressed [Finite ι] (he : PuiseuxBounds M p J e) (hJ : 1 ≤ J)
    (hp : M.Presents p) (hg : Cloth.Smooth g) :
    ∃ φ, FlattenedChart M p g e φ J := by
  obtain ⟨K, hK, hb⟩ := bound_cloth hg
  obtain ⟨C, hC, α, hα, hm⟩ := mill _ (one_le_mul_of_one_le_of_one_le hK hJ)
  obtain ⟨φ, -, ok⟩ := press hK hJ (zero_lt_one.trans hC) hα.1 hm hp hg hb he
  exact ⟨φ, ok⟩

lemma shiny_face [T2Space S] [Finite ι] (hp : M.Presents p) (hg : Cloth.Smooth g)
    (i : ι) : ∃ c, Shiny M p g c c.source ∧ c.target = p i '' IP := by
  let L := orient M i
  let f := (L.toContinuousLinearEquivOfDetNeZero orient_stretch.ne).toHomeomorph
  let e := f.toOpenPartialHomeomorph.trans (hp.chart i)
  have all : e.source ⊆ good M p 1 e := by
    intro z hz
    refine ⟨hz, ref_iff.mpr ⟨i, L z, L, ⟨hz.2, .of_forall fun x => ?_⟩, ?_, orient_stretch⟩⟩
    · change p i (L x) = _
      rw [map_sub, add_sub_cancel]
    · rw [orient_det]
      exact mul_self_pos.mpr sign_ne
  have hl : PuiseuxBounds M p 1 e := by rw [PuiseuxBounds, sdiff_eq_empty.mpr all]; exact Lines.empty
  obtain ⟨φ, hφ⟩ := hl.pressed le_rfl hp hg
  refine ⟨flat e φ, ?_, ?_⟩
  · rw [flat_source, Subset.antisymm all (fun _ hh => hh.1)]
    exact hφ.shiny
  · rw [flat_target, OpenPartialHomeomorph.trans_target]
    change (p i '' IP) ∩ _ ⁻¹' univ = _
    rw [preimage_univ, inter_univ]

lemma through [ReferenceCharts] [T2Space S] [Finite ι]
    (hp : M.Presents p) (hc : M.Closed) (hg : Cloth.Smooth g) (x : S) :
    ∃ J ≥ (1:ℝ), ∃ e φ, Reference M p J e ∧ x ∈ (flat e φ).target ∧ FlattenedChart M p g e φ J := by
  obtain ⟨J, hJ, k⟩ := ReferenceCharts.charts (Nat.card ι * 3)
  obtain ⟨e, he, rfl⟩ := k hp hc M.bounded x
  obtain ⟨φ, hφ⟩ := (loom he.toReference).pressed hJ.le hp hg
  exact ⟨J, hJ.le, e, φ, he.toReference, by
    rw [flat_target]; exact e.map_source (by simp [he.source]), hφ⟩

lemma shiny [ReferenceCharts] [T2Space S] [Finite ι]
    (hp : M.Presents p) (hc : M.Closed) (hg : Cloth.Smooth g) (x : S) :
    ∃ c U, Shiny M p g c U ∧ x ∈ c.target := by
  obtain ⟨_, _, _, _, _, hx, hφ⟩ := through hp hc hg x
  exact ⟨_, _, hφ.shiny, hx⟩

/-! ## Atlas -/

lemma Clear.test {r s U V : Set ℂ} (hr : Clear r U) (hs : Clear s V)
    (t : Gate) (ht : t.source ⊆ r) (ht' : t.target ⊆ s)
    (hg : ∀ z ∈ t.source, z ∈ U → t z ∈ V → DifferentiableAt ℂ t z) :
    ∀ z ∈ t.source, AnalyticAt ℂ t z := by
  refine hr.both hs t ht ht' fun z hz hy => ?_
  exact DifferentiableOn.analyticAt (fun _ hw =>
    (hg _ hw.2.1 hw.1 hw.2.2).differentiableWithinAt)
    ((hr.op.inter (t.isOpen_inter_preimage hs.op)).mem_nhds ⟨hz.2, hz.1, hy⟩)

variable {c d : OpenPartialHomeomorph ℂ S} {U V : Set ℂ}

lemma Shiny.coat (hp : M.Presents p) (hc : Shiny M p g c U)
    (hz : z ∈ U) (hb : b ∈ IP) (eq : p i b = c z) :
    Coat (facing M g i b) (c.symm ∘ p i) b := by
  obtain ⟨j, y, hy, eq', fog⟩ := hc.face z hz
  obtain ⟨rfl, rfl⟩ := hp.eq_of_mem_interior hb (interior_subset hy) (eq.trans eq'.symm)
  exact fog

-- Face-read germ identity, to cancel transition coordinates.
lemma read_germ (hp : M.Presents p) (hb : b ∈ IP) (hc : p i b ∈ c.target) :
    c ∘ (c.symm ∘ p i) =ᶠ[𝓝 b] p i :=
  (hp.continuousAt i hb).eventually (c.eventually_right_inverse hc)

lemma Shiny.compat (hp : M.Presents p) (hc : Shiny M p g c U)
    (hv : Clear d.source V)
    (hd : ∀ y ∈ V, ∀ i b, b ∈ IP → p i b = d y →
      Coat (facing M g i b) (d.symm ∘ p i) b) :
    ∀ z ∈ (c.trans d.symm).source, AnalyticAt ℂ (c.trans d.symm) z := by
  refine hc.clear.test hv _ inter_subset_left inter_subset_left fun x hx xu yv => ?_
  obtain ⟨i, b, hb, eq, fog⟩ := hc.face _ xu
  have fog' := hd _ yv i b hb (eq.trans (d.right_inv hx.2).symm)
  rw [← show (c.symm ∘ p i) b = x from (congrArg _ eq).trans (c.left_inv hx.1)]
  exact fog.split' (fog'.congr
    ((read_germ (c := c) hp hb (eq.symm ▸ c.map_source hx.1)).fun_comp d.symm))

section
variable [ChartedSpace ℂ S]

lemma conform_coat (hp : M.Realizes g p) (d : Tile S) (hb : b ∈ IP)
    (hx : p i b ∈ d.target) :
    Coat (facing M g i b) (d.symm ∘ p i) b := by
  obtain ⟨sm, tint⟩ := hp.conform i d b hb hx
  exact ⟨facing_ne hp.smooth (interior_subset hb), sm,
    tint_iff.mpr (by simpa only [facing_apply] using tint)⟩

lemma Shiny.maximal [IsSurface S] (hp : M.Realizes g p) (hc : Shiny M p g c U) :
    c.symm ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := by
  refine (Tile.ofHol c (fun z hz => ?_)).maximal
  let d := Tile.here (c z)
  have hd : c z ∈ d.target := Tile.mem_here _
  rw [d.holAt_target (c.continuousAt hz) hd, holAt_iff_analyticAt]
  exact hc.compat hp.toPresents (Clear.trivial d.open_source)
    (fun _ hy _ _ hb eq => conform_coat hp d hb (eq.symm ▸ d.map_source hy)) z ⟨hz, hd⟩

lemma FlattenedChart.flattened [IsSurface S] (hp : M.Realizes g p)
    (hr : Ratio C α φ) (h : FlattenedChart M p g e φ J) :
    Flattened C α g p e φ :=
  ⟨h.shiny.maximal hp, hr.fwd, hr.bwd, hr.zero, hr.one, h.null_iff, _, h.pulls, h.transfers⟩

end

-- Atlas setup as in Arcs.Curves.Geometry and PeriodBounds.SurfaceMetric.SphereDegree.
theorem realize [ReferenceCharts] [T2Space S] [Finite ι]
    (hp : M.Presents p) (hc : M.Closed) (hg : Cloth.Smooth g) :
    ∃ _ : ChartedSpace ℂ S, IsSurface S ∧ M.Realizes g p := by
  choose c U hs hm using shiny hp hc hg
  let : ChartedSpace ℂ S :=
    ⟨{e | ∃ V, Shiny M p g e.symm V}, fun x => (c x).symm, hm, fun x => ⟨_, hs x⟩⟩
  have : IsManifold 𝓘(ℂ) ω S := by
    apply isManifold_of_contDiffOn
    rintro e d ⟨_, he⟩ ⟨_, hd⟩ z hz
    exact (he.compat hp hd.clear (fun _ hy _ _ hb eq => hd.coat hp hy hb eq)
      z hz.1).contDiffAt.contDiffWithinAt
  have : CompactSpace S := hp.compact
  have : IsSurface S := { second := ChartedSpace.secondCountable_of_sigmaCompact ℂ S }
  refine ⟨_, this, hp, hc, hg, fun i d b hb ht => ?_⟩
  obtain ⟨e, he, eq⟩ := shiny_face hp hg i
  let c : Tile S := ⟨e, IsManifold.subset_maximalAtlas ⟨_, he⟩⟩
  have h : p i b ∈ c.target := show p i b ∈ e.target from eq.symm ▸ mem_image_of_mem _ hb
  have m : (c.symm ∘ p i) b ∈ (c.trans d.symm).source :=
    ⟨c.map_target h, by simpa [c.right_inv h] using ht⟩
  have fog : Coat (facing M g i b) (d.symm ∘ p i) b :=
    ((he.coat hp m.1 hb (c.right_inv h).symm).post m (c.analytic_change d m.1 m.2)).congr
      ((read_germ hp hb h).fun_comp d.symm).symm
  exact ⟨fog.smooth, by simpa only [facing_apply] using tint_iff.mp fog.tint⟩

section
variable [ChartedSpace ℂ S] [ChartedSpace ℂ T]

lemma face_tile [IsSurface S] [Finite ι] (hp : M.Realizes g p) (i : ι) :
    ∃ t : Tile S, t.target = p i '' IP := by
  obtain ⟨_, he, eq⟩ := shiny_face hp.toPresents hp.smooth i
  exact ⟨⟨_, he.maximal hp⟩, eq⟩

lemma shiny_tile [ReferenceCharts] [IsSurface S] [Finite ι]
    (hp : M.Realizes g p) (x : S) :
    ∃ (c : Tile S) (U : Set ℂ), Shiny M p g c.toOpenPartialHomeomorph U ∧ x ∈ c.target := by
  obtain ⟨_, _, hc, hx⟩ := shiny hp.toPresents hp.closed hp.smooth x
  exact ⟨⟨_, hc.maximal hp⟩, _, hc, hx⟩

lemma test (t : OpenPartialHomeomorph S T) {x : S} (hx : x ∈ t.source)
    {c : Tile S} {d : Tile T} (cx : x ∈ c.target) (dx : t x ∈ d.target)
    (hc : Clear c.source U) (hd : Clear d.source V)
    (h : ∀ z ∈ U, c z ∈ t.source → t (c z) ∈ d.target → d.symm (t (c z)) ∈ V →
      DifferentiableAt ℂ (d.symm ∘ t ∘ c) z) :
    HolAt t x := by
  let k := c.trans (t.trans d.symm)
  have an : AnalyticAt ℂ k (c.symm x) :=
    hc.test hd k inter_subset_left (inter_subset_left.trans inter_subset_left)
      (fun z hz zu => h z zu hz.2.1 hz.2.2) _ ⟨c.map_target cx, by simp [c.right_inv cx, hx, dx]⟩
  rw [d.holAt_target (t.continuousAt hx) dx, ← c.right_inv cx, c.holAt_source (c.map_target cx)]
  exact holAt_iff_analyticAt.mpr an

variable [ReferenceCharts] [IsSurface S] [Finite ι] [IsSurface T] [Finite κ]
  {N : Mesh κ} {q : κ → ℂ → T} {g' : Cloth κ}

lemma cross_tint (hp : M.Realizes g p) (hq : N.Realizes g' q)
    (t : OpenPartialHomeomorph S T)
    (h : ∀ i j, ∀ b ∈ IP, p i b ∈ t.source →
      ∀ w ∈ IP, t (p i b) = q j w →
        ∃ f, f b = w ∧ t ∘ p i =ᶠ[𝓝 b] q j ∘ f ∧ DifferentiableAt ℝ f b ∧
          Tint (facing M g i b) (facing N g' j w * fderiv ℝ f b)) :
    ∀ x ∈ t.source, HolAt t x := by
  intro x hx
  obtain ⟨c, U, hc, cx⟩ := shiny_tile hp x
  obtain ⟨d, V, hd, dx⟩ := shiny_tile hq (t x)
  refine test t hx cx dx hc.clear hd.clear fun z hz hz' hy hy' => ?_
  obtain ⟨i, b, hb, eq, hi⟩ := hc.face z hz
  obtain ⟨j, w, hw, eq', hj⟩ := hd.face _ hy'
  obtain ⟨f, rfl, germ, df, tint⟩ := h i j b hb (eq.symm ▸ hz') w hw
    (by rw [eq, eq', d.right_inv hy])
  have sz := hc.clear.sub hz
  have germ' : (d.symm ∘ t ∘ c) ∘ (c.symm ∘ p i) =ᶠ[𝓝 b] (d.symm ∘ q j) ∘ f :=
    (((read_germ (c := c.toOpenPartialHomeomorph) hp.toPresents hb
      (eq.symm ▸ c.map_source sz)).fun_comp t).trans germ).fun_comp d.symm
  rw [← show (c.symm ∘ p i) b = z from (congrArg _ eq).trans (c.left_inv sz)]
  refine hi.split ((hj.diff.comp _ df).congr_of_eventuallyEq germ') ?_
  rw [germ'.fderiv_eq, fderiv_comp _ hj.diff df]
  exact tint.trans (hj.tint.mul_right _)

end

theorem EdgeCharts.of_prerequisites [ReferenceCharts] : EdgeCharts where
  realize := WeakCalculus.realize
  seam hp t h x hx := by
    obtain ⟨c, U, hc, cx⟩ := shiny_tile hp x
    refine test t hx cx (Tile.mem_here _) hc.clear
      (Clear.trivial (Tile.here _).open_source) fun z hz ht hy _ => ?_
    obtain ⟨i, b, hb, eq, -⟩ := hc.face z hz
    exact (c.analytic (Tile.here _) (hc.clear.sub hz)
      (eq ▸ h i b hb (eq.symm ▸ ht)) hy).differentiableAt
  cross hp hq t h x hx := by
    obtain ⟨c, U, hc, cx⟩ := shiny_tile hp x
    obtain ⟨d, V, hd, dx⟩ := shiny_tile hq (t x)
    refine test t hx cx dx hc.clear hd.clear fun z hz ht hy hv => ?_
    obtain ⟨i, b, hb, eq, -⟩ := hc.face z hz
    obtain ⟨j, w, hw, eq', -⟩ := hd.face _ hv
    exact (c.analytic d (hc.clear.sub hz)
      (eq ▸ h i j b hb (eq.symm ▸ ht) ⟨_, hw, by rw [eq, eq', d.right_inv hy]⟩) hy).differentiableAt
  cross_metric hp hq t h := by
    refine cross_tint hp hq t fun i j b hb ht w hw eq => ?_
    obtain ⟨f, rfl, germ, df, pos, s, hs, sim⟩ := h i j b hb ht w hw eq
    refine ⟨f, rfl, germ, df, tint_of_similar ?_ hs (fun v => ?_)⟩
    · rw [Op.det_mul, facing_det, facing_det, ← mul_assoc, mul_mul_mul_comm, mul_right_comm]
      exact mul_pos pos (mul_pos (hp.smooth.pos _ _ (interior_subset hb))
        (hq.smooth.pos _ _ (interior_subset hw)))
    · rw [facing_norm, mul_apply_eq_comp, facing_norm]
      exact sim v
  matching hp hq t h := by
    refine cross_tint hp hq t fun i j b hb ht w hw eq => ?_
    obtain ⟨k, n, g, germ⟩ := h i b hb ht
    obtain ⟨rfl, rfl⟩ := hq.toPresents.eq_of_mem_interior hw (interior_subset hb)
      (eq.symm.trans germ.eq_of_nhds)
    exact ⟨id, rfl, germ, differentiableAt_id,
      by
        rw [show fderiv ℝ id w = (1:Op) from fderiv_id, mul_one]
        simp only [facing, orient, n, g]
        exact Tint.refl _⟩
  charts K J hK hJ := by
    obtain ⟨C, hC, α, hα, hm⟩ := mill _ (one_le_mul_of_one_le_of_one_le hK hJ)
    refine ⟨_, hC, _, hα, ?_⟩
    intro _ _ _ _ _ _ _ _ _ _ hp hb he
    obtain ⟨φ, hr, h⟩ := press hK hJ (zero_lt_one.trans hC) hα.1 hm
      hp.toPresents hp.smooth hb (loom he)
    exact ⟨φ, h.flattened hp hr⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus
