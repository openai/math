module

public import OAI.Yamabe.Surgery.Drilling.GlueCornerData
public import OAI.Yamabe.Manifolds.Tube.Gluing
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Manifolds.Smooth.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# The common boundary of the two caps

Rescaling preserves the surgery marking. In rescaled coordinates the marking
carries the old cap onto the new cap and intertwines the two collar maps.
Away from the core the marking and the angular twist are local diffeomorphisms.
-/

namespace OAI

@[expose] public noncomputable section

namespace Yamabe.Surgery.Drilling.CornerGluing

open Manifolds TorusCap Set

variable (j : ℕ)

def untwist (w : AmbientCapPoint) : AmbientCapPoint :=
  (w.1, w.2.1 - (8 * j + 1) • DiskBundle.arg w.1, w.2.2 - j • DiskBundle.arg w.1)

theorem untwist_left (w : AmbientCapPoint) : untwist j (cornerTwist j w) = w := by
  simp [untwist, cornerTwist]

theorem untwist_right (w : AmbientCapPoint) : cornerTwist j (untwist j w) = w := by
  simp [untwist, cornerTwist]

theorem twist_injective : Function.Injective (cornerTwist j) :=
  Function.LeftInverse.injective (untwist_left j)

theorem twist_bij (p : ℂ → Prop) :
    BijOn (cornerTwist j) {w | p w.1} {w | p w.1} :=
  ⟨fun _ h => h, (twist_injective j).injOn,
   fun w hw => ⟨untwist j w, hw, untwist_right j _⟩⟩

/-- In marked coordinates the twist becomes the identity. -/
theorem twist_cyl (v : ℝ × Tor3) (hv : 0 < v.1) :
    cornerTwist j (DiskBundle.markedPolar (.new j) v) = DiskBundle.markedPolar .old v := by
  rw [cornerTwist, DiskBundle.arg_markedPolar _ hv]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
    simp only [DiskBundle.markedPolar, DiskBundle.polar, Slope.multiplicity, Slope.index,
      add_smul, one_smul, smul_neg, zero_smul] <;> abel

/-! ## Rescaling -/

def scale (k : ℝ) (w : AmbientCapPoint) : AmbientCapPoint := ((k : ℂ) * w.1, w.2)

theorem scale_axis (k : ℝ) (w : AmbientCapPoint) (hw : w.1 = 0) : scale k w = w := by
  refine Prod.ext ?_ rfl
  simp [scale, hw]

theorem twist_scale {k : ℝ} (hk : 0 < k) (w : AmbientCapPoint) :
    cornerTwist j (scale k w) = scale k (cornerTwist j w) := by
  have h : DiskBundle.arg ((k : ℂ) * w.1) = DiskBundle.arg w.1 := by
    by_cases hw : w.1 = 0
    · simp [hw]
    have hr := mul_pos hk (norm_pos_iff.mpr hw)
    have he := DiskBundle.arg_mul_toCircle (DiskBundle.arg w.1) hr
    rw [Complex.ofReal_mul, mul_assoc, DiskBundle.norm_mul_toCircle_arg] at he
    exact he
  simp [cornerTwist, scale, h]

variable {X Y : Type}

theorem capped_scale (k : ℝ) (raw : AmbientCapPoint → X) (w : AmbientCapPoint) :
    capped 1 raw (scale k w) = capped k raw w := by
  apply congrArg raw
  refine Prod.ext ?_ rfl
  simp only [halfBack, scale, Complex.ofReal_one]
  ring

theorem scale_chart {k : ℝ} (hk : 0 < k) (raw : AmbientCapPoint → X) :
    capped k raw ∘ cornerTwist j = (capped 1 raw ∘ cornerTwist j) ∘ scale k := by
  funext w
  simp only [Function.comp_apply, twist_scale j hk, capped_scale]

theorem scale_small {r k : ℝ} (hk : 0 < k) (hs : k * 10 ≤ r)
    (w : AmbientCapPoint) (hw : ‖w.1‖ < 10) : ‖(scale k w).1‖ < r := by
  simpa [scale, abs_of_pos hk] using (mul_lt_mul_of_pos_left hw hk).trans_le hs

/-! ## TorusCap cuts -/

/-- The cap of radius one in an adapted chart. -/
def cap (c : AmbientCapPoint → X) : DiskBundle → X := c ∘ DiskBundle.val

theorem range_cap (c : AmbientCapPoint → X) :
    range (cap c) = c '' {w | ‖w.1‖ ≤ 1} := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨DiskBundle.val u, u.1.2, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(⟨w.1, hw⟩, w.2), rfl⟩

def cutDom : Set (ℝ × Tor3) := Ioo (-(1 / 4)) (1 / 4) ×ˢ univ

theorem cut_pos {v} (hv : v ∈ cutDom) : 0 < (DiskBundle.reverseRadius v).1 :=
  sub_pos.mpr (hv.1.2.trans (by norm_num))

/-- From collar to cap coordinates; first convert s to radius 1−s. -/
def cutCoords (p : Slope) : ℝ × Tor3 → AmbientCapPoint :=
    DiskBundle.markedPolar p ∘ DiskBundle.reverseRadius

theorem cut_norm (p : Slope) {v} (hv : v ∈ cutDom) :
    ‖(cutCoords p v).1‖ = 1 - v.1 :=
  (DiskBundle.radius_markedPolar _ _).trans (abs_of_pos (cut_pos hv))

theorem cut_small (p : Slope) {v} (hv : v ∈ cutDom) :
    ‖(cutCoords p v).1‖ < 10 := by
  rw [cut_norm _ hv]
  linarith [hv.1.1]

theorem cut_injective (p : Slope) : InjOn (cutCoords p) cutDom := by
  apply LeftInvOn.injOn (f₁' := DiskBundle.reverseRadius ∘ DiskBundle.uncyl p)
  intro v hv
  simp only [cutCoords, Function.comp_apply, DiskBundle.uncyl_markedPolar p (cut_pos hv), DiskBundle.reverseRadius_reverseRadius]

variable [TopologicalSpace X] [Space X] {c : AmbientCapPoint → X}

theorem val_small (u : DiskBundle) : ‖(DiskBundle.val u).1‖ < 10 :=
  lt_of_le_of_lt u.1.2 (by norm_num)

theorem cap_injective (ht : CornerChart 10 c) : Function.Injective (cap c) :=
  fun u v h => DiskBundle.val_injective (ht.inj (val_small u) (val_small v) h)

theorem cutEmb_injective (ht : CornerChart 10 c) (p : Slope) :
    InjOn (c ∘ cutCoords p) cutDom :=
  fun _ hu _ hv h => cut_injective p hu hv (ht.inj (cut_small p hu) (cut_small p hv) h)

/-- The two-sided tube through an adapted chart. -/
def cutTube (ht : CornerChart 10 c) (p : Slope) : Tube X Tor3 where
  side := .both
  width := 1 / 4
  width_pos := by norm_num
  embedding := c ∘ cutCoords p
  inv := Function.invFunOn (c ∘ cutCoords p) cutDom
  left_inv := (cutEmb_injective ht p).leftInvOn_invFunOn

theorem cutTube_agrees (ht : CornerChart 10 c) (p : Slope) :
    EqOn (cap c ∘ (DiskBundle.tube p).embedding) (cutTube ht p).embedding (DiskBundle.tube p).domain :=
  fun _ hv => congrArg c (DiskBundle.val_tube hv)

theorem cutTube_no (ht : CornerChart 10 c) (p : Slope) {v} (hv : v ∈ cutDom) (hne : v.1 < 0) :
    cutTube ht p v ∉ range (cap c) := by
  rintro ⟨u, eq⟩
  have e := ht.inj (val_small u) (cut_small p hv) eq
  have h₁ : ‖(DiskBundle.val u).1‖ ≤ 1 := u.1.2
  rw [e, cut_norm p hv] at h₁
  linarith

omit [TopologicalSpace X] [Space X] in
theorem off_core {x} (hx : x ∉ range (cap c)) :
    x ∉ (cornerSurgery j 10 c).core := by
  rw [range_cap] at hx
  rintro ⟨w, hw, rfl⟩
  change w.1 = 0 at hw
  exact hx ⟨w, show ‖w.1‖ ≤ 1 by simp [hw], rfl⟩

theorem seam_off_core (ht : CornerChart 10 c) (p : Slope) {x} (hx : x ∈ (cutTube ht p).seam) :
    x ∉ (cornerSurgery j 10 c).core := by
  rcases hx with ⟨y, rfl⟩
  have h : ((0 : ℝ), y) ∈ cutDom := ⟨⟨by norm_num, by norm_num⟩, trivial⟩
  rintro ⟨w, hw, eq⟩
  change w.1 = 0 at hw
  have e := ht.inj (v := w) (by rw [hw]; norm_num) (cut_small p h) eq
  have hz := cut_norm p h
  rw [← e, hw] at hz
  norm_num at hz

/-! ## The two cuts correspond -/

/-- Chart on the new side of the surgery with marking `f`.
The two caps match set-theoretically and the tubes match exactly.
`f` is a local diffeomorphism off the old core, so the
exterior gluing can be transported from the old to the new side. -/
def changed (c : AmbientCapPoint → X) (f : X ≃ Y) : AmbientCapPoint → Y := f ∘ c ∘ cornerTwist j

variable [TopologicalSpace Y] [Space Y] {f : X ≃ Y}

theorem cornerChart_changed {r : ℝ} (ht : CornerChart r c)
    (hd : (cornerSurgery j r c).IsSurgeryMarking f) :
    CornerChart r (changed j c f) where
  pos := ht.pos
  inj hv hw eq := twist_injective j
    (ht.inj (v := cornerTwist j _) (w := cornerTwist j _) hv hw (f.injective eq))
  la := hd.new_localDiffeomorphismAt

theorem map_cut (ht : CornerChart 10 c) (hd : (cornerSurgery j 10 c).IsSurgeryMarking f)
    {v} (hv : v ∈ cutDom) :
    f (cutTube ht .old v) = cutTube (cornerChart_changed j ht hd) (.new j) v :=
  congrArg (f ∘ c) (twist_cyl j _ (cut_pos hv)).symm

omit [TopologicalSpace X] [Space X] [TopologicalSpace Y] [Space Y] in
theorem cap_iff (c : AmbientCapPoint → X) (f : X ≃ Y) (x : X) :
    x ∈ range (cap c) ↔ f x ∈ range (cap (changed j c f)) := by
  rw [range_cap, range_cap]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨untwist j w, hw, congrArg (f ∘ c) (untwist_right j w)⟩
  · rintro ⟨w, hw, eq⟩
    exact ⟨cornerTwist j w, hw, f.injective eq⟩

/-! ## Local diffeomorphisms -/

open Filter Topology

theorem localDiffeomorphismAt_rev (v : ℝ × Tor3) :
    LocalDiffeomorphismAt ⊤ DiskBundle.reverseRadius v := by
  have h : Smooth ⊤ DiskBundle.reverseRadius := (smooth_const.sub smooth_fst).prodMk smooth_snd
  exact ⟨DiskBundle.reverseRadius, h.smoothAt, h.smoothAt, .of_forall DiskBundle.reverseRadius_reverseRadius, .of_forall DiskBundle.reverseRadius_reverseRadius⟩

theorem localDiffeomorphismAt_scale {k : ℝ} (hk : 0 < k) (w : AmbientCapPoint) :
    LocalDiffeomorphismAt ⊤ (scale k) w := by
  have h (r : ℝ) : Smooth ⊤ (scale r) := (smooth_const.mul smooth_fst).prodMk smooth_snd
  refine ⟨scale k⁻¹, (h k).smoothAt, (h k⁻¹).smoothAt, .of_forall ?_, .of_forall ?_⟩
  · intro; simp [scale, hk.ne']
  · intro; simp [scale, hk.ne']

/-- IsSurgeryMarking data are unaffected by rescaling the charts to any (sufficiently small) `k`. -/
theorem isSurgeryMarking_scale {r k : ℝ} {raw : AmbientCapPoint → X}
    (hd : (cornerSurgery j r (capped 1 raw)).IsSurgeryMarking f)
    (hk : 0 < k) (hs : k * 10 ≤ r) :
    (cornerSurgery j 10 (capped k raw)).IsSurgeryMarking f where
  mark_localDiffeomorphismAt x hx := hd.mark_localDiffeomorphismAt x (by
    rintro ⟨w, hw, rfl⟩
    exact hx ⟨w, hw, (capped_scale k raw w).symm.trans
      (congrArg _ (scale_axis k w hw))⟩)
  new_localDiffeomorphismAt w hw := by
    change LocalDiffeomorphismAt ⊤ (f ∘ capped k raw ∘ cornerTwist j) w
    rw [scale_chart j hk]
    exact (hd.new_localDiffeomorphismAt _ (scale_small hk hs w hw)).comp (localDiffeomorphismAt_scale hk w)

def MarkedPolarLocallyDiffeomorphic : Prop := ∀ (p : Slope) (v : ℝ × Tor3), 0 < v.1 → LocalDiffeomorphismAt ⊤ (DiskBundle.markedPolar p) v

theorem localDiffeomorphismAt_twist (hc : MarkedPolarLocallyDiffeomorphic) (w : AmbientCapPoint) (hw : w.1 ≠ 0) :
    LocalDiffeomorphismAt ⊤ (cornerTwist j) w := by
  -- Work in cylindrical coordinates so it's the identity.
  let v := DiskBundle.uncyl (.new j) w
  have hv : 0 < v.1 := norm_pos_iff.mpr hw
  suffices LocalDiffeomorphismAt ⊤ (cornerTwist j) (DiskBundle.markedPolar (.new j) (DiskBundle.uncyl (.new j) w)) by
    rwa [DiskBundle.markedPolar_uncyl] at this
  apply (hc (.new j) v hv).comp_right_iff.mp
  apply (hc .old v hv).congr
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hv)] with u hu
  exact twist_cyl j u hu

theorem open_zone (r : ℝ) : IsOpen {w : AmbientCapPoint | ‖w.1‖ < r} :=
  isOpen_lt continuous_fst.norm continuous_const

theorem compact_vertical {s : Set ℂ} (hs : IsCompact s) :
    IsCompact {w : AmbientCapPoint | w.1 ∈ s} := by
  rw [show {w : AmbientCapPoint | w.1 ∈ s} = s ×ˢ (univ : Set CoreTorus) by ext; simp]
  exact hs.prod isCompact_univ

theorem corner_good (hc : MarkedPolarLocallyDiffeomorphic) {r : ℝ} (ht : CornerChart r c) :
    (cornerSurgery j r c).SurgeryConditions where
  zone_open := open_zone r
  axis_compact := compact_vertical (isCompact_singleton (x := (0 : ℂ)))
  axis_sub _ hv := by
    change _ = 0 at hv
    change ‖_‖ < r
    simpa only [hv, norm_zero] using ht.pos
  tube_injective _ hv _ hw := ht.inj hv hw
  tube_localDiffeomorphismAt := ht.la
  twist_bij := twist_bij j (‖·‖ < r)
  twist_axis := twist_bij j (· = 0)
  twist_localDiffeomorphismAt v hv := localDiffeomorphismAt_twist j hc v hv.2
  stable := by
    refine ⟨{w | ‖w.1‖ ≤ r / 2}, fun _ hw => lt_of_le_of_lt hw (half_lt_self ht.pos),
      compact_vertical (s := {z | ‖z‖ ≤ r / 2}) ?_, ?_, twist_bij j (‖·‖ ≤ r / 2)⟩
    · simpa [Metric.closedBall] using isCompact_closedBall (0 : ℂ) (r / 2)
    intro w hw
    refine interior_maximal ?_ (open_zone (r / 2)) ?_
    · exact fun x h => show ‖x.1‖ ≤ r / 2 from le_of_lt h
    change w.1 = 0 at hw
    change ‖w.1‖ < r / 2
    simpa [hw] using half_pos ht.pos

/-! ## Tube and right inclusion -/

theorem tube_good (t : Tube X Tor3) (h : IsOpen t.domain)
    (hla : ∀ v ∈ t.domain, LocalDiffeomorphismAt ⊤ t.embedding v) : t.Regular where
  smoothOn v hv := (hla v hv).smoothAt.smoothWithin
  smoothOn_inv := by
    rintro _ ⟨v, hv, rfl⟩
    exact ((hla v hv).of_left
      (eventually_of_mem (h.mem_nhds hv) t.left_inv)).inv_smoothAt.smoothWithin
  sub := subset_univ _
  nhds := by
    rintro _ ⟨v, hv, rfl⟩
    rw [nhdsWithin_univ]
    exact (hla v hv).localHomeomorphismAt.image_mem (h.mem_nhds hv)

theorem cutTube_good (hc : MarkedPolarLocallyDiffeomorphic) (ht : CornerChart 10 c) (p : Slope) :
    (cutTube ht p).Regular :=
  tube_good _ (isOpen_Ioo.prod isOpen_univ) fun v hv =>
    (ht.la _ (cut_small p hv)).comp ((hc p _ (cut_pos hv)).comp (localDiffeomorphismAt_rev v))

theorem smooth_cap (ht : CornerChart 10 c) : Smooth ⊤ (cap c) :=
  fun u => (ht.la _ (val_small u)).smoothAt.comp
    ((smooth_subtype_val.comp_smoothAt smoothAt_fst).prodMk smoothAt_snd)

theorem closed_cap [T2Space X] (ht : CornerChart 10 c) : IsClosed (range (cap c)) :=
  (isCompact_range (smooth_cap ht).continuous).isClosed

theorem smoothOn_cap_inv (ht : CornerChart 10 c) {i : X → DiskBundle}
    (hi : Function.LeftInverse i (cap c)) :
    SmoothOn ⊤ i (range (cap c)) := by
  let s := {w : AmbientCapPoint | ‖w.1‖ < 10}
  let j := Function.invFunOn c s
  have hinj : InjOn c s := fun _ hv _ hw => ht.inj hv hw
  have hl : LeftInvOn j c s := hinj.leftInvOn_invFunOn
  have hs : SmoothOn ⊤ j (range (cap c)) := by
    rintro _ ⟨u, rfl⟩
    have hu : DiskBundle.val u ∈ s := val_small u
    exact ((ht.la _ hu).of_left
      (eventually_of_mem ((open_zone 10).mem_nhds hu) hl)).inv_smoothAt.smoothWithin
  -- The cap inverse agrees with the chart inverse, landing in the disk bundle.
  have h : SmoothOn ⊤ (DiskBundle.val ∘ i) (range (cap c)) := by
    apply hs.congr
    rintro _ ⟨u, rfl⟩
    rw [Function.comp_apply, hi u]
    exact (hl (val_small u)).symm
  exact SmoothOn.prodMk (smoothOn_subtype_iff.mpr h.fst) h.snd

theorem nhds_of_not_seam (ht : CornerChart 10 c) {u : DiskBundle} {p : Slope}
    (hu : u ∉ (DiskBundle.tube p).seam) : range (cap c) ∈ 𝓝 (cap c u) := by
  have hus : ‖(DiskBundle.val u).1‖ < 1 :=
    lt_of_le_of_ne u.1.2 (mt DiskBundle.mem_tube_seam.mpr hu)
  rw [range_cap]
  exact (ht.la _ (val_small u)).localHomeomorphismAt.image_mem
    (continuous_fst.norm.continuousAt (ge_mem_nhds hus))

end Yamabe.Surgery.Drilling.CornerGluing

end

end OAI
