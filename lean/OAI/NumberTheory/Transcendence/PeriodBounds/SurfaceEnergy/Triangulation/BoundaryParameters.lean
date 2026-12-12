module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.CutIncidence

/-!
# Filling a triangle after turning the dials on its three edges

*Arithmetic estimates* §C7 (6518), smooth triangulation.

Moved out of Dial; there via Kinetic we conclude:
`fill`: given three increasing diffeomorphisms on the three edges of a
triangle, extend to a smooth diffeomorphism of the closed triangle.
One edge at a time; keep height constant. See `Lower.slide`.

This resolves parametrizations once tile edges match as point sets.
Replaces the paper's interpolation, polygon and smallness arguments.
Related: MeshCosts.Tilt interior adjustments; uses MetricMesh.Patch.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff

local notation "I" => Icc (0:ℝ) 1
local notation "J" => Ioo (0:ℝ) 1

/-- Increasing diffeomorphism on [0,1]. For convenience extended smoothly. -/
structure Dial (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  zero : f 0 = 0
  one : f 1 = 1
  pos {t} : t ∈ I → 0 < deriv f t

variable {f : ℝ → ℝ}

lemma Dial.id : Dial id := ⟨contDiff_id, rfl, rfl, fun _ => by simp⟩

lemma Dial.strict (h : Dial f) : StrictMonoOn f I :=
  strictMonoOn_of_deriv_pos (convex_Icc ..) h.smooth.continuous.continuousOn
    fun _ ht => h.pos (interior_subset ht)

lemma Dial.image (h : Dial f) : f '' I = I := by
  simpa [h.zero, h.one] using ContinuousOn.image_Icc_of_monotoneOn
    zero_le_one h.smooth.continuous.continuousOn h.strict.monotoneOn

lemma Dial.maps (h : Dial f) : MapsTo f I I := mapsTo_iff_image_subset.mpr h.image.subset

lemma Dial.image_open (h : Dial f) : f '' J = J := by
  simpa [h.zero, h.one] using ContinuousOn.image_Ioo_of_strictMonoOn
    zero_le_one h.smooth.continuous.continuousOn h.strict

/-- Regular positive automorphism. -/
structure ShortCalibration (F : ℂ → ℂ) : Prop where
  bij : BijOn F patch patch
  signed {z} : z ∈ patch → Signed 1 F z

variable {F G : ℂ → ℂ}

lemma ShortCalibration.id : ShortCalibration id :=
  ⟨bijOn_id _, fun _ => ⟨contDiffAt_id, by simp [ContinuousLinearMap.det]⟩⟩

lemma ShortCalibration.comp (g : ShortCalibration G) (h : ShortCalibration F) : ShortCalibration (G ∘ F) := by
  refine ⟨g.bij.comp h.bij, fun {z} hz => ?_⟩
  simpa using (g.signed (h.bij.mapsTo hz)).comp (h.signed hz)

lemma ShortCalibration.maps (h : ShortCalibration F) : MapsTo F (interior patch) (interior patch) := by
  intro z hz
  obtain ⟨e,rfl,m⟩ := (h.signed (interior_subset hz)).chart
  rw [mem_interior_iff_mem_nhds, ← e.map_nhds_eq m]
  exact mem_map.mpr (mem_of_superset (mem_interior_iff_mem_nhds.mp hz) (
    show patch ⊆ e ⁻¹' patch from h.bij.mapsTo))

namespace Lower

/-- At height c, the barycentric weight s at the right vertex is sent to... -/
def slide (f : ℝ → ℝ) (c s : ℝ) :=
  ((1-c) * f s + c * s) / (f (1-c) + c)

variable {c s : ℝ}

lemma bottom (h : Dial f) (s) : slide f 0 s = f s := by simp [slide, h.one]

lemma den (h : Dial f) (hc : c ∈ I) : 0 < f (1-c) + c := by
  rcases hc.1.eq_or_lt with e|l
  · simp [← e, h.one]
  · exact add_pos_of_nonneg_of_pos (h.maps (one_sub_mem hc)).1 l

lemma left (h : Dial f) (c) : slide f c 0 = 0 := by simp [slide, h.zero]

lemma right (h : Dial f) (hc : c ∈ I) : slide f c (1-c) = 1-c := by
  rw [slide, div_eq_iff (den h hc).ne']
  ring

lemma slope (h : Dial f) (hc : c ∈ I) (hs : s ∈ I) :
    ∃ m > 0, HasDerivAt (slide f c) m s := by
  refine ⟨_, ?_, (((h.smooth.differentiable (by simp) s).hasDerivAt.const_mul (1-c)).add
    ((hasDerivAt_id' _).const_mul c)).div_const _⟩
  refine div_pos ?_ (den h hc)
  rw [mul_one]
  rcases hc.1.eq_or_lt with e|l
  · simpa [← e] using h.pos hs
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hc.2) (h.pos hs).le) l

lemma slide_bij (h : Dial f) (hc : c ∈ I) :
    BijOn (slide f c) (Icc 0 (1-c)) (Icc 0 (1-c)) := by
  have sub : Icc 0 (1-c) ⊆ I := Icc_subset_Icc le_rfl (sub_le_self _ hc.1)
  have ct : ContinuousOn (slide f c) (Icc 0 (1-c)) := fun _ hs =>
    (slope h hc (sub hs)).choose_spec.2.continuousAt.continuousWithinAt
  have st : StrictMonoOn (slide f c) (Icc 0 (1-c)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc ..) ct fun s hs => ?_
    obtain ⟨m,p,d⟩ := slope h hc (sub (interior_subset hs))
    rwa [d.deriv]
  have im := ct.image_Icc_of_monotoneOn (sub_nonneg.mpr hc.2) st.monotoneOn
  rw [left h, right h hc] at im
  exact ⟨mapsTo_iff_image_subset.mpr im.subset, st.injOn, im.symm.subset⟩

def alt (j : Fin 3) (z : ℂ) := wt z (j+2)
def foot (j : Fin 3) (z : ℂ) := wt z (j+1)

lemma region (j : Fin 3) {z : ℂ} :
    z ∈ patch ↔ alt j z ∈ I ∧ foot j z ∈ Icc 0 (1-alt j z) := by
  unfold alt foot
  refine ⟨fun h => ⟨wt_mem h _, wt_nonneg h _, ?_⟩, ?_⟩
  · linarith [wt_add z j, wt_nonneg h j]
  rintro ⟨⟨a,_⟩,b,d⟩
  rw [mem_patch_iff]
  intro k
  rcases trichotomy3 j k with rfl|rfl|rfl
  · linarith [wt_add z k]
  · exact b
  · exact a

lemma alt_shift (z : ℂ) (j : Fin 3) (r : ℝ) : alt j (z + r • spur j) = alt j z := by
  have : j+1 ≠ j+2 ∧ j ≠ j+2 := by revert j; decide
  unfold alt spur
  rw [weight_shift]
  simp [wt_corner, this]

lemma foot_shift (z : ℂ) (j : Fin 3) (r : ℝ) : foot j (z + r • spur j) = foot j z + r := by
  unfold foot spur
  rw [weight_shift]
  simp [wt_corner]

lemma eq_of {z w : ℂ} {j} (a : alt j z = alt j w) (b : foot j z = foot j w) : z = w := by
  refine eq_of_wt (j+1) b ?_
  rw [add_assoc, show (1:Fin 3) + 1 = 2 from rfl]
  exact a

def turn (f : ℝ → ℝ) (j : Fin 3) (z : ℂ) :=
  z + (slide f (alt j z) (foot j z) - foot j z) • spur j

lemma first (j z) : alt j (turn f j z) = alt j z := alt_shift ..

lemma last (j z) : foot j (turn f j z) = slide f (alt j z) (foot j z) := by
  rw [turn, foot_shift, add_sub_cancel]

lemma bij (h : Dial f) (j) : BijOn (turn f j) patch patch := by
  refine ⟨fun z hz => ?_, fun z hz w hw eq => ?_, fun z hz => ?_⟩
  · rw [region j, first, last]
    obtain ⟨a,b⟩ := (region j).mp hz
    exact ⟨a, (slide_bij h a).mapsTo b⟩
  · have a := congrArg (alt j) eq
    rw [first, first] at a
    refine eq_of a ?_
    rw [region j, a] at hz
    rw [region j] at hw
    apply (slide_bij h hw.1).injOn hz.2 hw.2
    simpa [last, a] using congrArg (foot j) eq
  · obtain ⟨a,b⟩ := (region j).mp hz
    obtain ⟨r,u,v⟩ := (slide_bij h a).surjOn b
    refine ⟨z + (r-foot j z) • spur j, ?_, eq_of (j := j) ?_ ?_⟩
    · rw [region j, alt_shift, foot_shift, add_sub_cancel]
      exact ⟨a,u⟩
    · rw [first, alt_shift]
    · rwa [last, alt_shift, foot_shift, add_sub_cancel]

lemma regular (h : Dial f) (j) {z} (hz : z ∈ patch) :
    ContDiffAt ℝ ∞ (turn f j) z := by
  have a : ContDiffAt ℝ ∞ (alt j) z := (weight_smooth _).contDiffAt
  have b : ContDiffAt ℝ ∞ (foot j) z := (weight_smooth _).contDiffAt
  have sm := h.smooth
  have n := (den h ((region j).mp hz).1).ne'
  unfold turn slide
  fun_prop (disch := exact n)

lemma signed (h : Dial f) (j) {z} (hz : z ∈ patch) :
    Signed 1 (turn f j) z := by
  let L := fderiv ℝ (turn f j) z
  have d : HasFDerivAt (turn f j) L z :=
    ((regular h j hz).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨m,mp,dm⟩ := slope h ((region j).mp hz).1 (show foot j z ∈ I from wt_mem hz _)
  let v := spur j
  have eigen : L v = m • v := by
    have p : HasDerivAt (turn f j ∘ beam z v) (L v) 0 :=
      (show HasFDerivAt (turn f j) L (beam z v 0) by rwa [beam_zero]).comp_hasDerivAt _ (beam_deriv ..)
    apply p.unique
    have eq : turn f j ∘ beam z v = fun t =>
        z + (slide f (alt j z) (foot j z + t) - foot j z) • v := by
      funext t
      simp only [Function.comp_apply, turn, beam, v, alt_shift, foot_shift]
      module
    rw [eq]
    have der : HasDerivAt (fun t => slide f (alt j z) (foot j z + t)) m 0 := by
      simpa only [mul_one, Function.comp_def] using
        (HasDerivAt.comp (0:ℝ)
          (show HasDerivAt (slide f (alt j z)) m (foot j z + 0) by simpa)
          ((hasDerivAt_id' _).const_add (foot j z)))
    exact ((der.sub_const _).smul_const v).const_add _
  obtain ⟨w,p⟩ := Parade.blade_positive (spur_ne j)
  have keep : blade v (L w) = blade v w := by
    have comp : blade v ∘ turn f j = blade v := by
      have zero : blade v v = 0 := by simp [blade, mul_comm]
      funext z
      rw [Function.comp_apply, turn, map_add, map_smul,
        show blade v (spur j) = 0 from zero, smul_zero, add_zero]
    have dc := (blade v).hasFDerivAt.comp z d
    rw [comp] at dc
    exact DFunLike.congr_fun (dc.unique (blade v).hasFDerivAt) w
  have det := blade_map L v w
  rw [eigen, blade_smul, keep] at det
  refine ⟨regular h j hz, ?_⟩
  change 0 < 1 * L.det
  rwa [one_mul, ← mul_right_cancel₀ p.ne' det]

lemma twirl (h : Dial f) (j) : ShortCalibration (turn f j) := ⟨bij h j, signed h j⟩

lemma self (h : Dial f) (j t) : turn f j (edge j t) = edge j (f t) := by
  apply eq_of (j := j)
  · rw [first]
    simp [alt, wt_edge_third]
  · rw [last]
    simp [foot, alt, wt_edge_third, wt_edge_second, bottom h]

lemma other (h : Dial f) {j k} (ne : k ≠ j) {t} (ht : t ∈ I) :
    turn f j (edge k t) = edge k t := by
  let z := edge k t
  have zero : wt z (k+2) = 0 := wt_edge_third ..
  refine eq_of (first j z) ?_
  rw [last]
  rcases trichotomy3 j (k+2) with e|e|e
  · rw [e] at zero
    have : foot j z = 1 - alt j z := by unfold foot alt; linarith [wt_add z j]
    rw [this, right h (show alt j z ∈ I from wt_mem (edge_mem k ht) _)]
  · rw [e] at zero
    rw [show foot j z = 0 from zero, left h]
  · exact absurd (add_right_cancel e) ne

end Lower

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
