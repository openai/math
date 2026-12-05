module

public import OAI.Yamabe.Surgery.FrameHolonomy.BlockPaths
public import OAI.Yamabe.Surgery.Seam.RotationData
public import OAI.Yamabe.Surgery.Holonomy.PathWeights

namespace OAI

/-!
# Horizontal sections, II: transitions across seams

Work with an abstract `QuotientMaps`, which provides maps from the two blocks
and equations they satisfy at the seams. Compare frames across each
seam over two ranges:

* the awning (thick front bases);
* each collar of the base.

This gives the seam weights (`BlockSections.seam`) and the jump formula for the
frames in the collars (`BlockSections.cornerSection_jump`).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace Yamabe.Surgery.FrameHolonomy

open Filter Set Topology

/-!
## Pushing out of thin collars

To compare across a seam we first work outside the region of cuff rotations.
Here we check that a suitable thick part of the front half is connected,
and select launch points for comparing across each collar.
-/

section Thick

open Pants
open Klein (width)

/-- Front interior avoiding all edges, at depth at least `ρ` in every cuff. -/
def thick (ρ : ℝ) : Set Pants :=
  halfOpen false ∩ {x | ∀ i, ρ ≤ depth i x}

namespace CollarPush

open Classical in
def push (ρ : ℝ) (x : Pants) : Pants :=
  if h : ∃ i, depth i x < ρ then
    cuff h.choose (ρ, (inverseCollar h.choose x).2)
  else x

variable {ρ : ℝ}

theorem push_eq {x : Pants} (hx : ∀ i, ρ ≤ depth i x) :
    push ρ x = x := by
  rw [push, dite_eq_right (by simpa using hx)]

theorem push_band (hw : ρ < width) {i : Fin 3} {x : Pants} (hx : x ∈ Pants.band i) :
    push ρ x = cuff i (max ρ (depth i x), (inverseCollar i x).2) := by
  rw [push]
  split
  next h =>
    have he : depth h.choose x < ρ := h.choose_spec
    have heq : h.choose = i := by
      by_contra hn
      exact Set.disjoint_left.mp (disjoint_band _ _ hn) (he.trans hw) hx
    rw [heq] at he ⊢
    rw [max_eq_left he.le]
  next h =>
    push Not at h
    rw [max_eq_right (h i), ← inverseCollar_fst i x hx]
    exact (cuff_inverseCollar i x hx).symm

theorem continuous_push (hw : ρ < width) : Continuous (push ρ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hd : ∀ i, ρ < depth i x
  · have he : ∀ᶠ y in 𝓝 x, ∀ i, ρ < depth i y :=
      eventually_all.mpr fun i =>
        (continuous_depth i).continuousAt.eventually (lt_mem_nhds (hd i))
    exact continuousAt_id.congr_of_eventuallyEq
      (he.mono fun _ hy => push_eq fun i => (hy i).le)
  push Not at hd
  obtain ⟨i, hi⟩ := hd
  have hx : x ∈ Pants.band i := hi.trans_lt hw
  let f (y : Pants) := (max ρ (depth i y), (inverseCollar i y).2)
  have hc : ContinuousAt f x :=
    (continuousAt_const.sup (continuous_depth i).continuousAt).prodMk
      (continuousAt_inverseCollar i x hx).snd
  have hf : |(f x).1| < width :=
    abs_lt.mpr ⟨(depth_gt i x).trans_le (le_max_right ..), max_lt hw hx⟩
  apply ((continuousAt_cuff i hf).comp hc).congr_of_eventuallyEq
  filter_upwards [(isOpen_band i).mem_nhds hx] with y hy
  exact push_band hw hy

theorem thick_of_depth (hp : 0 < ρ) (hw : ρ < width) {i : Fin 3} {x : Pants}
    (hi : depth i x = ρ) (hs : x ∈ side false) (he : ∀ j, x ∉ edge j) :
    x ∈ thick ρ := by
  have hd (j : Fin 3) : ρ ≤ depth j x := by
    rcases eq_or_ne i j with rfl|hne
    · exact hi.ge
    · have hgj : x ∉ Pants.band j :=
        Set.disjoint_left.mp (disjoint_band _ _ hne) (hi.trans_lt hw)
      exact hw.le.trans (not_lt.mp hgj)
  exact ⟨⟨⟨(interior_iff x).mpr (fun j => hp.trans_le (hd j)), hs⟩, he⟩, hd⟩

theorem image_push (hp : 0 < ρ) (hw : ρ < width) :
    push ρ '' halfOpen false = thick ρ := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hd : ∀ i, ρ ≤ depth i x
    · rw [push_eq hd]
      exact ⟨hx, hd⟩
    push Not at hd
    obtain ⟨i, hi⟩ := hd
    have hb : x ∈ Pants.band i := hi.trans hw
    let y := inverseCollar i x
    let z := (ρ, y.2)
    have heq : cuff i y = x := cuff_inverseCollar i x hb
    have hy : |y.1| < width := inverseCollar_width i x hb
    have hz : |z.1| < width := by simpa [z, abs_of_pos hp]
    rw [push_band hw hb, max_eq_left hi.le]
    refine thick_of_depth hp hw (depth_cuff i hz) ?_ (fun j => ?_)
    · exact (cuff_side i false hz).mpr ((cuff_side i false hy).mp (heq.symm ▸ hx.1.2))
    · intro he
      have he' := (cuff_edge i j hy).mpr ((cuff_edge i j hz).mp he)
      exact hx.2 j (heq ▸ he')
  · exact fun x hx => ⟨x, hx.1, push_eq hx.2⟩

end CollarPush

variable {ρ : ℝ}

theorem preconnected_thick (hp : 0 < ρ) (hw : ρ < width) :
    IsPreconnected (thick ρ) := by
  rw [← CollarPush.image_push hp hw]
  exact (preconnected_halfOpen false).image _ (CollarPush.continuous_push hw).continuousOn

theorem angle_ne {x y : ℝ} (hl : x < y) (hr : y < x + 1) :
    (x : UnitAddCircle) ≠ ↑y :=
  fun he => hl.ne <| (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (a := x) ⟨le_rfl, hl.trans hr⟩ ⟨hl.le, hr⟩).mp he

/-- Launch base on a cuff, raw angle 0. -/
def launch (ρ : ℝ) (i : Fin 3) : Pants :=
  cuffL i (ρ, -mark i)

theorem launch_thick (hp : 0 < ρ) (hw : ρ < width) (i : Fin 3) :
    launch ρ i ∈ thick ρ := by
  have hr : (ρ, -mark i) ∈ ribbon := ⟨hp.le, hw⟩
  have hc : |((ρ, (-mark i : ℝ)) : ℝ × UnitAddCircle).1| < width := ribbon_width hr
  apply CollarPush.thick_of_depth hp hw (depth_cuff i hc)
  · exact side_front i hr (by simp [raw])
  · intro j he
    rcases (cuff_edge i j hc).mp he with ⟨-, ha⟩ | ⟨-, ha⟩
    · exact angle_ne (by linarith) (by linarith) ha
    · exact angle_ne (by linarith) (by linarith) ha.symm

/-- The edge to be drilled is met only on cuffs 1 and 2, at half angle. -/
theorem off_edge_zero (i : Fin 3) (q b : ℝ) (hw : |q| < width)
    (ha : i ≠ 0 → |b| < 1/2) :
    cuffL i (q, b) ∉ edge 0 := by
  intro he
  rcases (cuff_edge i 0 (x := (q, b)) hw).mp he with ⟨hi, hb⟩ | ⟨hi, hb⟩
  · have hi' : i = 2 := (by decide : ∀ j : Fin 3, 0 = j+1 → j=2) _ hi
    subst i
    have := abs_lt.mp (ha (by decide))
    change (b : UnitAddCircle) = ↑((1/4 - -(1/4)) : ℝ) at hb
    exact angle_ne (by linarith) (by linarith) hb
  · have hi' : i = 1 := (by decide : ∀ j : Fin 3, 0 = j-1 → j=1) _ hi
    subst i
    have := abs_lt.mp (ha (by decide))
    change (b : UnitAddCircle) = ↑((-(1/4) - 1/4) : ℝ) at hb
    exact angle_ne (by linarith) (by linarith) hb.symm

theorem mark_small (i : Fin 3) : |mark i| < 1/2 := by
  unfold mark
  split_ifs <;> norm_num

end Thick

/-!
## Crossing over thick regions

We isolate here just the seam formulas needed to compute transitions.
They concern two overlapping ranges:

* Over thick front bases (the "awning"), no rotation; the image base
  is in a known half. Use the real lift of the shear.
* Down each cuff collar, use continuous lifts of the rotations.

This section handles the first range.
-/

section Awning

open DiscreteConnection Pants
open Seam (rotHi rotLo)

/-- Source point in a glued face, fiber coordinate `a`, base `x`. -/
def source (e : Seam) (a : ℝ) (x : Pants) : Pants × Pants :=
  (cuffL e.cuff (0, a), x)

/-- Point in the matched face with the given coordinates there. -/
def target (e : Seam) (a : ℝ) (x : Pants) : Pants × Pants :=
  (x, cuffL e.dst.cuff (0, a))

/-- Target fiber angle on the awning. -/
def aw (e : Seam) (a : ℝ) (x : Pants) : ℝ :=
  -(e.sign : ℝ) * (a + e.alphaLift x)

/-- Target fiber angle on the collar, with base angle `b`. -/
def destFiber (e : Seam) (j : Fin 3) (a b : ℝ) : ℝ :=
  -(e.sign : ℝ) * (a + e.twist j * b) + e.shift j

def drift (e : Seam) (j : Fin 3) (q : ℝ) : ℝ :=
  e.rotAdd (e.perm j) q - e.rotFinal (e.perm j)

/-- Target base angle on the collar. -/
def destBase (e : Seam) (j : Fin 3) (q b : ℝ) : ℝ :=
  e.sign * b + drift e j q

structure Signs : Prop where
  alpha_continuous (e : Seam) : ContinuousOn e.alphaLift (thick rotHi)
  drift_continuous (e j) : Continuous (drift e j)
  drift_zero (e j q) : q ∈ Icc 0 rotLo → drift e j q = 0
  fiber_launch (e j a) : aw e a (launch rotHi j) = destFiber e j a (-mark j)
  base_launch (e j) :
    destBase e j rotHi (-mark j) = e.rearShift (e.perm j) - mark (e.perm j)
  iso_launch (e : Seam) (j) :
    e.iso (launch rotHi j) = cuffL (e.perm j) (rotHi, destBase e j rotHi (-mark j))

local notation "Pair" => Pants × Pants

/-- Projection of blocks and exterior inclusions used in the jump calculation. -/
structure QuotientMaps (X : Type) [TopologicalSpace X] where
  proj : Bool → (Pair) → X
  S : Set X
  proj_continuous (b) : ContinuousOn (proj b) (core ×ˢ core)
  inside (b) : MapsTo (proj b) (interior core ×ˢ interior core) S
  fst (e : Seam) (a) (x) :
    e ≠ ⟨false, 0⟩ → x ∈ interior core → (e = ⟨true, 0⟩ → x ∉ edge 0) →
    proj e.block (source e a x) ∈ S
  snd (a) (x) :
    x ∈ interior core → x ∉ edge 0 →
    proj false (target ⟨false, 0⟩ a x) ∈ S
  signs : Signs
  aw_eq (e : Seam) (a) (x) :
    x ∈ thick rotHi →
    proj e.block (source e a x) = proj e.dst.block (target e (aw e a x) (e.iso x))
  collar_eq (e : Seam) (j a q b) :
    q ∈ Ico 0 Klein.width →
    proj e.block (source e a (cuffL j (q, b))) =
      proj e.dst.block (target e (destFiber e j a b) (cuffL (e.perm j) (q, destBase e j q b)))

variable {X : Type} [TopologicalSpace X]
variable {G : Type} [Group G] {A : X → X → G}

namespace QuotientMaps

variable (R : QuotientMaps X)

def zone (b : Bool) : Set (Pair) :=
  core ×ˢ core ∩ R.proj b ⁻¹' R.S

theorem sandwich (b : Bool) : BetweenCoreProducts (R.zone b) :=
  ⟨fun _ hz => ⟨⟨interior_subset hz.1, interior_subset hz.2⟩, R.inside b hz⟩,
    inter_subset_left⟩

theorem flat (hA : Flat A R.S) (b : Bool) :
    Flat (pull A (R.proj b)) (R.zone b) :=
  hA.pull ((R.proj_continuous b).mono inter_subset_left) (fun _ hz => hz.2)

end QuotientMaps

structure BlockSections (R : QuotientMaps X) (A : X → X → G) where
  sections (b : Bool) : HorizontalSection (R.zone b) (pull A (R.proj b))

theorem lo_pos : 0 < rotLo := by norm_num [rotLo]
theorem hi_pos : 0 < rotHi := by norm_num [rotHi]
theorem lo_width : rotLo < Klein.width := by norm_num [rotLo, Klein.width]
theorem hi_width : rotHi < Klein.width := by norm_num [rotHi, Klein.width]

theorem ribbon_zero (a : ℝ) : (0, a) ∈ ribbon :=
  ⟨le_rfl, hi_pos.trans hi_width⟩

def basepoint : Pants := launch rotHi 0

theorem basepoint_mem : basepoint ∈ thick rotHi :=
  launch_thick hi_pos hi_width _

namespace BlockSections

variable {R : QuotientMaps X} (L : BlockSections R A)

/-- Transition constant across a seam, based on the awning. -/
def seam (e : Seam) : G :=
  (L.sections e.block).firstSection e.cuff false (0, -e.alphaLift basepoint) basepoint /
    (L.sections e.dst.block).secondSection e.dst.cuff e.flip (e.iso basepoint) (0, 0)

theorem exists_normalized (R : QuotientMaps X) (hA : Flat A R.S) :
    ∃ L : BlockSections R A, L.seam ⟨false, 1⟩ = 1 := by
  let e : Seam := ⟨false, 1⟩
  obtain ⟨C⟩ := HorizontalSection.nonempty (R.sandwich false) (R.flat hA false)
  let g := C.firstSection e.cuff false (0, -e.alphaLift basepoint) basepoint
  have ha : |raw e.dst.cuff (0, 0)| ≤ 1/4 := by
    change |(0:ℝ) + 1/4| ≤ 1/4
    norm_num
  obtain ⟨D, hD⟩ := HorizontalSection.prescribe_secondSection (R.sandwich true) (R.flat hA true)
    e.dst.cuff e.flip (e.iso basepoint) _ ha g
  let L : BlockSections R A := ⟨fun | false => C | true => D⟩
  exact ⟨L, div_eq_one.mpr hD.symm⟩

end BlockSections

/-- Compare frames over two parameterizations into paired blocks. -/
theorem match_ratio {R : QuotientMaps X} {Y : Type} [TopologicalSpace Y] {d : Set Y}
    (b c : Bool) (p q : Y → (Pair))
    (he : ∀ y ∈ d, R.proj b (p y) = R.proj c (q y))
    {f g : Y → G}
    (hf : Horizontal (pull (pull A (R.proj b)) p) d f)
    (hg : Horizontal (pull (pull A (R.proj c)) q) d g)
    (hc : IsPreconnected d) {x y : Y} (hx : x ∈ d) (hy : y ∈ d) :
    f x / g x = f y / g y := by
  refine hf.div_eq ?_ hc hx hy
  intro z hz
  filter_upwards [hg z hz, self_mem_nhdsWithin] with w hw hw'
  change g z * A (R.proj b (p z)) (R.proj b (p w)) = g w
  rw [he z hz, he w hw']
  exact hw

variable {R : QuotientMaps X}

namespace QuotientMaps

/-- Inclusion at a glued pair in an open face, by checking avoidance of
the drilled arc on the relevant side. -/
theorem visible (R : QuotientMaps X) (e : Seam) (a d : ℝ) (x y : Pants)
    (he : R.proj e.block (source e a x) = R.proj e.dst.block (target e d y))
    (hx : x ∈ interior core) (hy : y ∈ interior core)
    (h9 : e = ⟨true, 0⟩ → x ∉ edge 0)
    (h0 : e = ⟨false, 0⟩ → y ∉ edge 0) :
    R.proj e.block (source e a x) ∈ R.S := by
  by_cases h : e = ⟨false, 0⟩
  · subst e
    rw [he]
    exact R.snd d y hy (h0 rfl)
  · exact R.fst e a x h hx h9

end QuotientMaps

theorem continuous_iso (e : Seam) : Continuous e.iso :=
  continuous_symm e.perm e.flip

theorem iso_side (e : Seam) {x : Pants} (hx : x ∈ thick rotHi) :
    e.iso x ∈ side e.flip := by
  simpa [Seam.iso] using (symm_mem_side e.perm e.flip false x).mpr hx.1.1.2

theorem iso_interior (e : Seam) {x : Pants} (hx : x ∈ thick rotHi) :
    e.iso x ∈ interior core :=
  (symm_mem_interior_core e.perm e.flip x).mpr hx.1.1.1

private theorem iso_clean (e : Seam) {x : Pants} (hx : x ∈ thick rotHi) :
    e.iso x ∉ edge 0 := by
  obtain ⟨i, hi⟩ := e.perm.surjective 0
  rw [← hi]
  exact mt (symm_mem_edge ..).mp (hx.1.2 i)

namespace QuotientMaps

theorem aw_mem (R : QuotientMaps X) (e : Seam) (a : ℝ) {x : Pants}
    (hx : x ∈ thick rotHi) :
    source e a x ∈ R.zone e.block ∧
      target e (aw e a x) (e.iso x) ∈ R.zone e.dst.block := by
  have xi := hx.1.1.1
  have yi := iso_interior e hx
  have he := R.aw_eq e a x hx
  have hs := R.visible _ _ _ _ _ he xi yi (fun _ => hx.1.2 _) (fun _ => iso_clean e hx)
  have ht := hs
  rw [he] at ht
  exact ⟨⟨⟨ribbon_core _ (ribbon_zero _), interior_subset xi⟩, hs⟩,
    ⟨interior_subset yi, ribbon_core _ (ribbon_zero _)⟩, ht⟩

end QuotientMaps

namespace BlockSections

variable (L : BlockSections R A)

theorem aw_jump (e : Seam) (a : ℝ) {x : Pants}
    (hx : x ∈ thick rotHi) :
    (L.sections e.block).firstSection e.cuff false (0, a) x =
      L.seam e * (L.sections e.dst.block).secondSection e.dst.cuff e.flip (e.iso x) (0, aw e a x) := by
  let d : Set (ℝ × Pants) := univ ×ˢ thick rotHi
  let u (z : ℝ × Pants) : ℝ × ℝ := (0, z.1)
  let v (z : ℝ × Pants) : ℝ × ℝ := (0, aw e z.1 z.2)
  let y (z : ℝ × Pants) := e.iso z.2
  have hd : IsPreconnected d :=
    isPreconnected_univ.prod (preconnected_thick hi_pos hi_width)
  have uc : ContinuousOn u d := continuousOn_const.prodMk continuousOn_fst
  have vc : ContinuousOn v d := continuousOn_const.prodMk <| continuousOn_const.mul
    (continuousOn_fst.add ((R.signs.alpha_continuous e).comp continuousOn_snd (fun _ h => h.2)))
  have hf := (L.sections e.block).horizontal_firstSection e.cuff false u Prod.snd uc continuousOn_snd
    (fun _ h => ⟨ribbon_zero _, h.2.1.1.2, (R.aw_mem e _ h.2).1⟩)
  have hg := (L.sections e.dst.block).horizontal_secondSection e.dst.cuff e.flip y v
    ((continuous_iso e).comp continuous_snd).continuousOn vc
    (fun _ h => ⟨iso_side e h.2, ribbon_zero _, (R.aw_mem e _ h.2).2⟩)
  have hm := match_ratio (R := R) _ _ _ _ (fun _ h => R.aw_eq e _ _ h.2)
    hf hg hd (x := (a, x)) (y := (-e.alphaLift basepoint, basepoint))
    ⟨trivial, hx⟩ ⟨trivial, basepoint_mem⟩
  have hz : v (-e.alphaLift basepoint, basepoint) = (0, 0) := by simp [v, aw]
  dsimp only at hm
  rw [hz] at hm
  exact eq_mul_of_div_eq hm

end BlockSections

end Awning

/-!
## Crossing in collars

Extend the transition calculation through the cuff rotations and down
to the corners. For an arc seam we restrict to angles avoiding the arc.
The interval of angles can drift as we traverse a rotation; nevertheless
the comparison region remains connected.
-/

section Jump

open DiscreteConnection Pants
open Seam (rotHi rotLo)

/-- Does this collar need a slit for a drilling arc? -/
def Slit (e : Seam) (j : Fin 3) : Prop :=
  (e = ⟨true, 0⟩ ∧ j ≠ 0) ∨ (e = ⟨false, 0⟩ ∧ e.perm j ≠ 0)

/-- Base angle on the arc side (irrelevant on seams without the arc). -/
def arcAngle (e : Seam) (j : Fin 3) (q b : ℝ) : ℝ :=
  if e = ⟨false, 0⟩ then destBase e j q b else b

def Allowed (e : Seam) (j : Fin 3) (q b : ℝ) : Prop :=
  Slit e j → |arcAngle e j q b| < 1/2

theorem allowed_small (h : Signs) (e : Seam) (j : Fin 3) (q b : ℝ)
    (hq : q ∈ Icc 0 rotLo) (hb : Slit e j → |b| < 1/2) :
    Allowed e j q b := by
  intro hs
  rw [arcAngle]
  split
  · have hn : e.sign = -1 := by subst e; rfl
    simpa [destBase, hn, h.drift_zero _ _ _ hq] using hb hs
  · exact hb hs

theorem allowed_launch (h : Signs) (e : Seam) (j : Fin 3) :
    Allowed e j rotHi (-mark j) := by
  intro _
  rw [arcAngle]
  split
  · have hf : e.flip = false := by subst e; rfl
    rw [h.base_launch]
    simpa [Seam.rearShift, hf] using mark_small (e.perm j)
  · rw [abs_neg]
    exact mark_small j

theorem arcAngle_invol (e : Seam) (j : Fin 3) (q b : ℝ) :
    arcAngle e j q (arcAngle e j q b) = b := by
  unfold arcAngle
  split
  · have hn : e.sign = -1 := by subst e; rfl
    simp only [destBase, hn, Int.cast_neg, Int.cast_one]
    ring
  · rfl

theorem destBase_continuous (h : Signs) (e : Seam) (j : Fin 3) :
    Continuous fun x : ℝ × ℝ => destBase e j x.1 x.2 :=
  (continuous_const.mul continuous_snd).add ((h.drift_continuous e j).comp continuous_fst)

theorem arcAngle_continuous (h : Signs) (e : Seam) (j : Fin 3) :
    Continuous fun x : ℝ × ℝ => arcAngle e j x.1 x.2 := by
  by_cases he : e = ⟨false, 0⟩
  · simpa [arcAngle, he] using destBase_continuous h e j
  · simpa [arcAngle, he] using (continuous_snd (X := ℝ) (Y := ℝ))

variable {X : Type} [TopologicalSpace X]

namespace QuotientMaps

variable (R : QuotientMaps X)

def corridor (e : Seam) (j : Fin 3) (a : ℝ) : Set (ℝ × ℝ) :=
  {x | x ∈ ribbon ∧ Allowed e j x.1 x.2 ∧
    R.proj e.block (source e a (cuffL j x)) ∈ R.S}

theorem collar_mem (e : Seam) (j : Fin 3) (a q b : ℝ)
    (hq : q ∈ Ioo 0 Klein.width) (ha : Allowed e j q b) :
    R.proj e.block (source e a (cuffL j (q, b))) ∈ R.S := by
  have hq' : q ∈ Ico 0 Klein.width := ⟨hq.1.le, hq.2⟩
  have hw : |q| < Klein.width := by rw [abs_of_pos hq.1]; exact hq.2
  have hi (k : Fin 3) (t : ℝ) : cuffL k (q, t) ∈ interior core :=
    (cuff_interior k (x := (q, t)) hw).mpr hq.1
  refine R.visible _ _ _ _ _ (R.collar_eq e j a q b hq') (hi _ _) (hi _ _)
    (fun he => off_edge_zero _ _ _ hw ?_) (fun he => off_edge_zero _ _ _ hw ?_)
  · intro hj
    have hn : e ≠ ⟨false, 0⟩ := by subst e; decide
    simpa [arcAngle, hn] using ha (Or.inl ⟨he, hj⟩)
  · intro hj
    simpa [arcAngle, he] using ha (Or.inr ⟨he, hj⟩)

theorem corridor_launch (e : Seam) (j : Fin 3) (a : ℝ) :
    (rotHi, -mark j) ∈ R.corridor e j a :=
  let ha := allowed_launch R.signs e j
  ⟨⟨hi_pos.le, hi_width⟩, ha, R.collar_mem _ _ _ _ _ ⟨hi_pos, hi_width⟩ ha⟩

theorem corridor_connected (e : Seam) (j : Fin 3) (a : ℝ) :
    IsPreconnected (R.corridor e j a) := by
  let T (x : ℝ × ℝ) := (x.1, arcAngle e j x.1 x.2)
  have cT : Continuous T := continuous_fst.prodMk (arcAngle_continuous R.signs e j)
  let v := {u : ℝ | Slit e j → |u| < 1/2}
  have cv : IsPreconnected v := by
    by_cases hs : Slit e j
    · have hv : v = Ioo (-(1/2)) (1/2) := by ext; simp only [v, mem_ofPred_eq, hs,
        true_implies, abs_lt, mem_Ioo]
      rw [hv]
      exact isPreconnected_Ioo
    · have hv : v = univ := by ext; simp [v, hs]
      rw [hv]
      exact isPreconnected_univ
  let d := Ioo 0 Klein.width ×ˢ v
  have cd : IsPreconnected d := isPreconnected_Ioo.prod cv
  apply (cd.image T cT.continuousOn).subset_closure
  · rintro _ ⟨⟨q, b⟩, ⟨hq, hb⟩, rfl⟩
    have ha : Allowed e j q (arcAngle e j q b) := by
      intro hs
      rw [arcAngle_invol]
      exact hb hs
    exact ⟨⟨hq.1.le, hq.2⟩, ha, R.collar_mem _ _ _ _ _ hq ha⟩
  · rintro ⟨q, b⟩ ⟨hq, ha, -⟩
    have ht : T (q, b) ∈ closure d := by
      unfold d
      rw [closure_prod_eq, closure_Ioo Klein.width_pos.ne]
      exact ⟨⟨hq.1, hq.2.le⟩, subset_closure ha⟩
    simpa [T, arcAngle_invol] using mem_closure_image cT.continuousAt ht

end QuotientMaps

variable {G : Type} [Group G]

/-- Correction at target base cuff `k`. -/
def corr (e : Seam) (k : Fin 3) (r : Fin 3 → G) : G :=
  if e.flip = true ∧ k = 2 then period r 1 else 1

private theorem hat_corr (e : Seam) (k : Fin 3) (r : Fin 3 → G)
    (h2 : r 2 = 1) (h : Bool → G) :
    h e.flip = corr e k r * hat r k (e.rearShift k) h := by
  cases hf : e.flip with
  | false =>
    simp only [corr, Seam.rearShift, hf, Bool.false_eq_true, false_and, ite_false, one_mul]
    rw [hat_front_zero _ _ _ _ (by norm_num)]
  | true =>
    simp only [corr, Seam.rearShift, hf, true_and, ite_true]
    have hc : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases hc k with rfl | rfl | rfl
    · change _ = 1 * hat r 0 (-(1/2)) h
      rw [hat_neg_half, one_mul]
      change _ = r 2 * _
      rw [h2, one_mul]
    · change _ = 1 * hat r 1 (1/2) h
      rw [hat_pos_half, one_mul]
      change _ = r 2 * _
      rw [h2, one_mul]
    · change _ = period r 1 * hat r 2 (1/2) h
      rw [hat_pos_half]
      change _ = r 2 * (r 0)⁻¹ * (r 0 * _)
      rw [h2, one_mul, inv_mul_cancel_left]

private theorem HorizontalSection.secondSection_cornerSection {B : Set (Pants × Pants)}
    {A : (Pants × Pants) → (Pants × Pants) → G}
    (C : HorizontalSection B A) (e : Seam) (k j : Fin 3) (x y : ℝ × ℝ)
    (hx : raw k x = e.rearShift k) :
    C.secondSection j e.flip (cuffL k x) y = corr e k C.r * C.cornerSection k j x y := by
  rw [HorizontalSection.cornerSection, hx]
  exact hat_corr e k C.r C.r_two (fun a => C.secondSection j a (cuffL k x) y)

variable {R : QuotientMaps X} {A : X → X → G}

namespace BlockSections

variable (L : BlockSections R A) (e : Seam) (j : Fin 3) (a : ℝ)

def jump : G :=
  L.seam e * corr e (e.perm j) (L.sections e.dst.block).r

private def sourceCC (x : ℝ × ℝ) : G :=
  (L.sections e.block).cornerSection e.cuff j (0, a) x

private def targetCC (x : ℝ × ℝ) : G :=
  (L.sections e.dst.block).cornerSection (e.perm j) e.dst.cuff
    (x.1, destBase e j x.1 x.2) (0, destFiber e j a x.2)

private theorem launch_jump :
    L.sourceCC e j a (rotHi, -mark j) =
      L.jump e j * L.targetCC e j a (rotHi, -mark j) := by
  rw [sourceCC, HorizontalSection.cornerSection_firstSection _ _ _ _ _ (by simp [raw])]
  change (L.sections e.block).firstSection e.cuff false (0, a) (launch rotHi j) = _
  rw [L.aw_jump e a (launch_thick hi_pos hi_width j),
    R.signs.iso_launch, R.signs.fiber_launch]
  have hb : raw (e.perm j) (rotHi, destBase e j rotHi (-mark j)) =
      e.rearShift (e.perm j) := by simp [raw, R.signs.base_launch]
  rw [HorizontalSection.secondSection_cornerSection _ _ _ _ _ _ hb, ← mul_assoc]
  rfl

private theorem corridor_jump (x : ℝ × ℝ) (hx : x ∈ R.corridor e j a) :
    L.sourceCC e j a x = L.jump e j * L.targetCC e j a x := by
  let d := R.corridor e j a
  let u (z : ℝ × ℝ) := (z.1, destBase e j z.1 z.2)
  let v (z : ℝ × ℝ) : ℝ × ℝ := (0, destFiber e j a z.2)
  have uc : ContinuousOn u d :=
    (continuous_fst.prodMk (destBase_continuous R.signs e j)).continuousOn
  have vc : ContinuousOn v d := by
    unfold v destFiber
    exact (continuous_const.prodMk
      ((continuous_const.mul
        (continuous_const.add (continuous_const.mul continuous_snd))).add
        continuous_const)).continuousOn
  have hf := (L.sections e.block).horizontal_cornerSection (d := d)
    e.cuff j (fun _ => (0, a)) id continuousOn_const continuousOn_id
    (fun z hz => ⟨ribbon_zero _, hz.1,
      ⟨ribbon_core _ (ribbon_zero _), ribbon_core _ hz.1⟩, hz.2.2⟩)
  have hm (z) (hz : z ∈ d) :
      u z ∈ ribbon ∧ v z ∈ ribbon ∧
        (cuffL (e.perm j) (u z), cuffL e.dst.cuff (v z)) ∈ R.zone e.dst.block := by
    have hu : u z ∈ ribbon := hz.1
    have hs : R.proj e.block (source e a (cuffL j (z.1, z.2))) ∈ R.S := hz.2.2
    rw [R.collar_eq _ _ _ _ _ hz.1] at hs
    exact ⟨hu, ribbon_zero _, ⟨ribbon_core _ hu, ribbon_core _ (ribbon_zero _)⟩, hs⟩
  have hg := (L.sections e.dst.block).horizontal_cornerSection _ _ u v uc vc hm
  have hr := match_ratio (R := R) (f := L.sourceCC e j a) (g := L.targetCC e j a)
    _ _ _ _ (fun z hz => R.collar_eq e j a z.1 z.2 hz.1)
    hf hg (R.corridor_connected e j a) hx (R.corridor_launch ..)
  apply eq_mul_of_div_eq
  rw [hr, L.launch_jump, mul_div_cancel_right]

theorem cornerSection_jump (q b : ℝ) (hq : q ∈ Icc 0 rotLo)
    (hb : Slit e j → |b| < 1/2)
    (hs : R.proj e.block (source e a (cuffL j (q, b))) ∈ R.S) :
    (L.sections e.block).cornerSection e.cuff j (0, a) (q, b) =
      L.jump e j * (L.sections e.dst.block).cornerSection (e.perm j) e.dst.cuff
        (q, e.sign * b) (0, destFiber e j a b) := by
  have hm : (q, b) ∈ R.corridor e j a :=
    ⟨⟨hq.1, hq.2.trans_lt lo_width⟩, allowed_small R.signs _ _ _ _ hq hb, hs⟩
  simpa only [sourceCC, targetCC, destBase, R.signs.drift_zero _ _ _ hq, add_zero]
    using L.corridor_jump e j a (q, b) hm

end BlockSections

namespace QuotientMaps

theorem cornerSection_mem (R : QuotientMaps X) (e : Seam) (j : Fin 3) (a q b : ℝ)
    (hq : q ∈ Ioc 0 rotLo) (hb : Slit e j → |b| < 1/2) :
    R.proj e.block (source e a (cuffL j (q, b))) ∈ R.S :=
  R.collar_mem _ _ _ _ _ ⟨hq.1, hq.2.trans_lt lo_width⟩
    (allowed_small R.signs _ _ _ _ ⟨hq.1.le, hq.2⟩ hb)

theorem cornerSection_arrival (R : QuotientMaps X) (e : Seam) (j : Fin 3) (a q b : ℝ)
    (hq : q ∈ Icc 0 rotLo) :
    R.proj e.block (source e a (cuffL j (q, b))) =
      R.proj e.dst.block
        (target e (destFiber e j a b) (cuffL (e.perm j) (q, e.sign * b))) := by
  rw [R.collar_eq _ _ _ _ _ ⟨hq.1, hq.2.trans_lt lo_width⟩, destBase,
    R.signs.drift_zero _ _ _ hq, add_zero]

end QuotientMaps

end Jump

/-!
## Reading off the weights
-/

section Weights

open Holonomy

theorem slit_true {s : Sector} (h : Slit s.edge s.cuff) : slit s = true := by
  simpa [slit] using h.symm

variable {X G : Type} [TopologicalSpace X] [Group G]
variable {R : QuotientMaps X} {A : X → X → G}

namespace BlockSections

variable (L : BlockSections R A) (htree : L.seam ⟨false, 1⟩ = 1)

def weights (htree : L.seam ⟨false, 1⟩ = 1) : Weights G where
  first i := period (L.sections i.block).r i.cuff
  second j := period (L.sections j.block).s j.cuff
  seam := L.seam
  first_mul b := period_mul (L.sections b).r
  second_mul b := period_mul (L.sections b).s
  commute b i j := commute_periods i j (L.sections b).commute
  tree := htree

theorem jump_eq (s : Sector) :
    L.jump s.edge s.cuff = (L.weights htree).jump s := by
  have flip_case :
      ∀ t : Sector, (t.edge.flip = true ∧ t.edge.perm t.cuff = 2) ↔ t = ⟨⟨false, 1⟩, 1⟩ :=
    by decide
  simp only [jump, corr, Weights.jump, flip_case]
  split
  · subst s
    rfl
  · rfl

theorem plain_of_weights
    (hf : ∀ i, (L.weights htree).first i = 1)
    (hs : ∀ i, (L.weights htree).second i = 1)
    (b : Bool) : (L.sections b).HasTrivialHolonomies :=
  (L.sections b).trivialHolonomies_of_period (fun i => hf ⟨b, i⟩) (fun j => hs ⟨b, j⟩)

end BlockSections

end Weights

end Yamabe.Surgery.FrameHolonomy

end

end

end OAI
