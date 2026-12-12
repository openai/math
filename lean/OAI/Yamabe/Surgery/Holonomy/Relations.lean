module

public import OAI.Yamabe.Surgery.EulerCharacteristic.FillingConnected
import OAI.Yamabe.Surgery.Holonomy.Peripheral
import OAI.Yamabe.Surgery.TorusSurgery.Descent
import OAI.Yamabe.Surgery.Holonomy.Presentation
import OAI.Yamabe.Surgery.ArcTorus.Tube
import OAI.Yamabe.Surgery.Drilling.GlueCoordinateChartIdentities
import OAI.Yamabe.Surgery.BlockPoint.Topology
import OAI.Yamabe.FillingGroup.Triviality
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

/-!
# Simple connectivity of the corner fillings

The horizontal frames on the exterior give a system of transition
functions. The seam relations and the two peripheral relations make
their values satisfy the filling group presentation. Triviality of
that group forces trivial holonomy and hence simple connectivity.
-/

namespace OAI

noncomputable section

/-!
## The group presentation in terms of transition functions

Orienting each seam from the first face to the second reverses the
last three seam generators.
-/

namespace Yamabe.Surgery.Holonomy.Weights

variable {G : Type} [Group G] (w : Weights G)

private structure Relations (j : ℕ) : Prop where
  fiber (e : Seam) :
    w.first e * w.seam e = w.seam e * w.second e.dst ^ (-e.sign)
  base (s : Sector) (ok : slit s = false) :
    w.second ⟨s.edge.block, s.cuff⟩ *
      w.first s.edge ^ (-(s.edge.twist s.cuff)) * w.jump s =
      w.jump s * w.first s.next.edge ^ s.edge.sign
  vertex : ∃ h : Sector → G, ∀ s, ordinary s → h s = w.jump s * h s.next
  arc :
    w.first ⟨false, 2⟩ * (w.seam ⟨false, 0⟩)⁻¹ * w.second ⟨false, 2⟩ * w.seam ⟨false, 0⟩ *
      w.seam ⟨false, 2⟩ * w.second ⟨true, 0⟩ = 1
  corner : (w.seam ⟨false, 2⟩ * w.seam ⟨true, 2⟩) ^ (8 * j + 3) *
    w.first ⟨false, 2⟩ ^ (11 * j + 4) = 1

open Yamabe.FillingGroup

private def gen : Generator → G
  | .a => w.first ⟨false, 0⟩
  | .b => w.first ⟨false, 1⟩
  | .c => w.first ⟨false, 2⟩
  | .d => w.second ⟨false, 0⟩
  | .e => w.second ⟨false, 1⟩
  | .f => w.second ⟨false, 2⟩
  | .g => w.second ⟨true, 1⟩
  | .h => w.second ⟨true, 2⟩
  | .i => w.second ⟨true, 0⟩
  | .j => w.first ⟨true, 0⟩
  | .k => w.first ⟨true, 2⟩
  | .l => w.first ⟨true, 1⟩
  | .x => w.seam ⟨false, 0⟩
  | .y => w.seam ⟨false, 2⟩
  | .w => (w.seam ⟨true, 0⟩)⁻¹
  | .z => (w.seam ⟨true, 2⟩)⁻¹
  | .v => (w.seam ⟨true, 1⟩)⁻¹

private theorem commWord {x y : G} (h : x * y = y * x) : x * y * x⁻¹ * y⁻¹ = 1 := by
  rw [h]
  group

private theorem cyclicWord {x y z : G} (h : x * y * z = 1) : y * z * x = 1 := by
  calc
    _ = x⁻¹ * (x * y * z) * x := by group
    _ = _ := by rw [h]; group

-- Print a word by accumulating on the right, in the exact shape used
-- by `FillingGroup.word`. Helpers omit the tree edge and exponent 0.
private def forward (e : Seam) : G :=
  if e.block then (w.seam e)⁻¹⁻¹ else w.seam e

private theorem forward_eq (e : Seam) : forward w e = w.seam e := by
  simp [forward]

private def thenJump (g : G) (s : Sector) : G :=
  if s.edge = ⟨false, 1⟩ then
    if s = ⟨⟨false, 1⟩, 1⟩ then g * w.first ⟨true, 1⟩ else g
  else g * forward w s.edge

private def thenBack (g : G) (s : Sector) : G :=
  if s.edge = ⟨false, 1⟩ then
    if s = ⟨⟨false, 1⟩, 1⟩ then g * (w.first ⟨true, 1⟩)⁻¹ else g
  else g * (w.seam s.edge)⁻¹

private theorem jump_writing (g : G) (s : Sector) :
    thenJump w g s = g * w.jump s ∧ thenBack w g s = g * (w.jump s)⁻¹ := by
  by_cases h : s = ⟨⟨false, 1⟩, 1⟩
  · subst s
    simp [thenJump, thenBack, jump, w.tree]
  · by_cases k : s.edge = ⟨false, 1⟩
    · simp [thenJump, thenBack, jump, h, k, w.tree]
    · simp [thenJump, thenBack, jump, h, k, forward_eq]

private def thenLetter (g m : G) (n : ℤ) : G :=
  if n = -1 then g * m⁻¹ else if n = 1 then g * m else if n = 0 then g else g * m ^ n

private theorem letter_writing (g m : G) (n : ℤ) :
    thenLetter g m n = g * m ^ n := by
  unfold thenLetter
  split
  · subst n; simp
  split
  · subst n; simp
  split
  · subst n; simp
  · rfl

variable {w} {j : ℕ} (h : w.Relations j)
include h

private theorem baseWord (s : Sector) (ok : slit s = false := by decide) :
    let r := thenLetter (w.second ⟨s.edge.block, s.cuff⟩) (w.first s.edge) (-(s.edge.twist s.cuff))
    let t := thenLetter (thenJump w r s) (w.first s.next.edge) (-s.edge.sign)
    thenBack w t s = 1 := by
  dsimp only
  rw [(jump_writing ..).2, letter_writing, (jump_writing ..).1, letter_writing,
    h.base s ok, zpow_neg]
  group

private theorem fiberWord (e : Seam) :
    thenLetter (w.first e * w.seam e) (w.second e.dst) e.sign * (w.seam e)⁻¹ = 1 := by
  rw [letter_writing, h.fiber, zpow_neg]
  group

private theorem fiberTree :
    w.first ⟨false, 1⟩ * w.second ⟨true, 1⟩ = 1 := by
  have H : w.first ⟨false, 1⟩ * w.seam ⟨false, 1⟩ * w.second ⟨true, 1⟩ *
      (w.seam ⟨false, 1⟩)⁻¹ = 1 := fiberWord h ⟨false, 1⟩
  simpa only [w.tree, mul_one, inv_one] using H

private theorem fiberRev (e : Seam) :
    thenLetter (w.second e.dst * (w.seam e)⁻¹) (w.first e) e.sign * (w.seam e)⁻¹⁻¹ = 1 := by
  rw [letter_writing, inv_inv]
  have hx : w.first e = w.seam e * w.second e.dst ^ (-e.sign) * (w.seam e)⁻¹ := by
    rw [← h.fiber]
    group
  rw [hx]
  rcases e.sign_cases with H | H <;> rw [H] <;> group

-- Continue for n more crossings in the corner cycle.
private def iterateCrossings (w : Weights G) : ℕ → G → Sector → G
  | 0, g, _ => g
  | n + 1, g, s => iterateCrossings w n (thenJump w g s) s.next

private theorem vertexWord (s : Sector) (n : ℕ)
    (hOrd : ordinary s := by decide) (hFinal : Sector.next^[n] s.next = s := by decide)
    (hStart : s.edge ≠ ⟨false, 1⟩ := by decide) :
    iterateCrossings w n (forward w s.edge) s.next = 1 := by
  obtain ⟨p, hp⟩ := h.vertex
  have next : ∀ s, ordinary s → ordinary s.next := by decide
  have go (m : ℕ) (g : G) (t : Sector) (ht : ordinary t) :
      iterateCrossings w m g t * p (Sector.next^[m] t) = g * p t := by
    induction m generalizing g t with
    | zero => rfl
    | succ m ih =>
      rw [iterateCrossings, Function.iterate_succ_apply, ih _ _ (next t ht)]
      rw [(jump_writing ..).1, mul_assoc, ← hp t ht]
  have hsec : s ≠ ⟨⟨false, 1⟩, 1⟩ := by
    intro H
    exact hStart (congrArg Sector.edge H)
  apply mul_right_cancel (b := p s)
  conv => lhs; rhs; rw [← hFinal]
  rw [go _ _ _ (next _ hOrd), one_mul, hp s hOrd, forward_eq, jump, ite_eq_right hsec, mul_one]

private theorem relators : ∀ r, word w.gen r j = 1
  | .abc => w.first_mul false
  | .pantsDEF => w.second_mul false
  | .ghi => cyclicWord (w.second_mul true)
  | .jlk => w.first_mul true
  | .adAD => commWord (w.commute false 0 0)
  | .aeAE => commWord (w.commute false 0 1)
  | .afAF => commWord (w.commute false 0 2)
  | .bdBD => commWord (w.commute false 1 0)
  | .beBE => commWord (w.commute false 1 1)
  | .bfBF => commWord (w.commute false 1 2)
  | .cdCD => commWord (w.commute false 2 0)
  | .ceCE => commWord (w.commute false 2 1)
  | .cfCF => commWord (w.commute false 2 2)
  | .gjGJ => commWord (w.commute true 0 1).symm
  | .glGL => commWord (w.commute true 1 1).symm
  | .gkGK => commWord (w.commute true 2 1).symm
  | .hjHJ => commWord (w.commute true 0 2).symm
  | .hlHL => commWord (w.commute true 1 2).symm
  | .hkHK => commWord (w.commute true 2 2).symm
  | .ijIJ => commWord (w.commute true 0 0).symm
  | .ilIL => commWord (w.commute true 1 0).symm
  | .ikIK => commWord (w.commute true 2 0).symm
  | .axDX => fiberWord h ⟨false, 0⟩
  | .bg => fiberTree h
  | .cyhY => fiberWord h ⟨false, 2⟩
  | .ewjW => fiberRev h ⟨true, 0⟩
  | .fzKZ => fiberRev h ⟨true, 2⟩
  | .ivLV => fiberRev h ⟨true, 1⟩
  | .dJ => baseWord h ⟨⟨false, 1⟩, 0⟩
  | .eblKL => baseWord h ⟨⟨false, 1⟩, 1⟩
  | .fBL => baseWord h ⟨⟨false, 1⟩, 2⟩
  | .dyJY => baseWord h ⟨⟨false, 2⟩, 0⟩
  | .eyLY => baseWord h ⟨⟨false, 2⟩, 1⟩
  | .fyKY => baseWord h ⟨⟨false, 2⟩, 2⟩
  | .iJWCw => baseWord h ⟨⟨true, 0⟩, 0⟩
  | .exaX => baseWord h ⟨⟨false, 0⟩, 1⟩
  | .iVjv => baseWord h ⟨⟨true, 1⟩, 0⟩
  | .gLVkv => baseWord h ⟨⟨true, 1⟩, 1⟩
  | .hlVlv => baseWord h ⟨⟨true, 1⟩, 2⟩
  | .iKZbz => baseWord h ⟨⟨true, 2⟩, 0⟩
  | .gkZaz => baseWord h ⟨⟨true, 2⟩, 1⟩
  | .hZcz => baseWord h ⟨⟨true, 2⟩, 2⟩
  | .xWx => vertexWord h ⟨⟨false, 0⟩, 0⟩ 3
  | .xyWlZ => vertexWord h ⟨⟨false, 0⟩, 2⟩ 4
  | .VZ => vertexWord h ⟨⟨true, 1⟩, 1⟩ 2
  | .yVVW => vertexWord h ⟨⟨false, 2⟩, 1⟩ 3
  | .arc => h.arc
  | .corner => by
    change (w.seam ⟨false, 2⟩ * (w.seam ⟨true, 2⟩)⁻¹⁻¹) ^ (8 * j + 3) *
      w.first ⟨false, 2⟩ ^ (11 * j + 4) = 1
    rw [inv_inv]
    exact h.corner

private theorem Relations.trivial :
    (∀ e, w.first e = 1) ∧ (∀ e, w.second e = 1) ∧ (∀ e, w.seam e = 1) := by
  have ck : ∀ r ∈ Yamabe.FillingGroup.relators j, FreeGroup.lift w.gen r = 1 := by
    rintro _ ⟨r, rfl⟩
    rw [map_word, show FreeGroup.lift w.gen ∘ FreeGroup.of = w.gen from
      funext fun _ => FreeGroup.lift_apply_of]
    exact relators h _
  have k (r : Generator) : w.gen r = 1 := by
    rw [← PresentedGroup.toGroup.of ck,
      (fillingGroup_trivial j).elim (PresentedGroup.of r) 1, map_one]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_ | _, i⟩ <;> fin_cases i
    · exact k .a
    · exact k .b
    · exact k .c
    · exact k .j
    · exact k .l
    · exact k .k
  · rintro ⟨_ | _, i⟩ <;> fin_cases i
    · exact k .d
    · exact k .e
    · exact k .f
    · exact k .i
    · exact k .g
    · exact k .h
  · rintro ⟨_ | _, i⟩ <;> fin_cases i
    · exact k .x
    · exact w.tree
    · exact k .y
    · exact inv_eq_one.mp (k .w)
    · exact inv_eq_one.mp (k .v)
    · exact inv_eq_one.mp (k .z)

end Yamabe.Surgery.Holonomy.Weights

/-!
## The non-peripheral relations

Apply the frame relations at interior points of seams to get the fiber and
base relations, and at ordinary corner basepoints to get the vertex
compatibility relation.
-/

namespace Yamabe.Surgery.Holonomy

open Seam (rotLo)
open Set

private theorem rotPos : 0 < rotLo := by norm_num [rotLo]

variable {G : Type} [Group G] {A : blockManifold → blockManifold → G} {S : Set blockManifold} (L : PathRelations A S)

private theorem jump (s : Sector) (a b : ℝ) (hb : slit s = true → |b| < 1 / 2) :
    L.cornerSection s ((0, a), rotLo, b) = L.jump s * L.cornerSection s.next (arrival s a rotLo b) :=
  L.cornerSection_jump _ _ _ _ ⟨rotPos.le, le_rfl⟩ hb
    (L.cornerSection_mem _ _ _ _ ⟨rotPos, le_rfl⟩ hb)

private theorem jump_zero (s : Sector) :
    L.cornerSection s ((0, 0), rotLo, 0) =
      L.jump s * L.cornerSection s.next ((rotLo, 0), 0, s.edge.shift s.cuff) := by
  rw [jump L s _ _ (by intro; norm_num)]
  simp [arrival]

-- Read off the fiber conjugation at the first corner sector of the seam,
-- where there is no arm correction. Compare at angles (0,0) and (1,0);
-- these differ by a fiber turn on each side (−sign turns on arrival).
private theorem fiber_relation (e : Seam) :
    L.first e * L.seam e = L.seam e * L.second e.dst ^ (-e.sign) := by
  let s : Sector := ⟨e, 0⟩
  have hd : L.jump s = L.seam e := by simp [s, Weights.jump]
  let c := L.cornerSection s.next ((rotLo, 0), 0, e.shift 0)
  have h0 : L.cornerSection s ((0, 0), rotLo, 0) = L.seam e * c := by rw [jump_zero, hd]
  have h1 : L.cornerSection s ((0, 1), rotLo, 0) = L.first e * L.cornerSection s ((0, 0), rotLo, 0) := by
    simpa [s] using L.cornerSection_period s 0 0 rotLo 0 1 0
  have h2 : L.cornerSection s.next (arrival s 1 rotLo 0) = L.second e.dst ^ (-e.sign) * c := by
    have ha : arrival s 1 rotLo 0 =
        ((rotLo, (0 : ℝ) + (0 : ℤ)), 0, e.shift 0 + ((-e.sign : ℤ) : ℝ)) := by
      simp [arrival, s, add_comm]
    rw [ha, L.cornerSection_period, zpow_zero, one_mul]
    rfl
  apply mul_right_cancel (b := c)
  rw [mul_assoc, ← h0, ← h1, jump L s _ _ (by intro; norm_num), hd, h2, mul_assoc]

-- When there is no slit in the base angle here, compare at (0,0) and
-- (−twist,1); after the seam crossing the difference touches only one cuff.
private theorem base_relation (s : Sector) (ok : slit s = false) :
    L.second ⟨s.edge.block, s.cuff⟩ *
      L.first s.edge ^ (-(s.edge.twist s.cuff)) * L.jump s =
      L.jump s * L.first s.next.edge ^ s.edge.sign := by
  let m := -(s.edge.twist s.cuff)
  let c := L.cornerSection s.next ((rotLo, 0), 0, s.edge.shift s.cuff)
  have h1 :
      L.cornerSection s ((0, (m : ℝ)), rotLo, 1) =
        L.second ⟨s.edge.block, s.cuff⟩ * L.first s.edge ^ m * L.cornerSection s ((0, 0), rotLo, 0) := by
    have hc : Commute (L.first s.edge) (L.second ⟨s.edge.block, s.cuff⟩) :=
      L.commute s.edge.block s.edge.cuff s.cuff
    rw [← (hc.zpow_left m).eq]
    simpa using L.cornerSection_period s 0 0 rotLo 0 m 1
  have h2 : L.cornerSection s.next (arrival s m rotLo 1) = L.first s.next.edge ^ s.edge.sign * c := by
    have ha : arrival s m rotLo 1 =
        ((rotLo, 0 + (s.edge.sign : ℝ)), 0, s.edge.shift s.cuff + (0 : ℤ)) := by
      simp [arrival, m]
    rw [ha, L.cornerSection_period, zpow_zero, mul_one]
  have h0 : L.cornerSection s ((0, 0), rotLo, 0) = L.jump s * c := jump_zero L s
  apply mul_right_cancel (b := c)
  rw [mul_assoc, ← h0, ← h1, jump L s _ _ (by simp [ok]), h2, mul_assoc]

private theorem exists_vertex_labels
    (h : ∀ s : Sector, ordinary s → cornerMap s ((0, 0), 0, 0) ∈ S) :
    ∃ p : Sector → G, ∀ s, ordinary s → p s = L.jump s * p s.next := by
  refine ⟨fun s => L.cornerSection s ((0, 0), 0, 0), ?_⟩
  intro s hs
  have noShift : ∀ s : Sector, ordinary s → s.edge.shifted s.cuff = false := by decide
  have ha : arrival s 0 0 0 = ((0, 0), 0, 0) := by simp [arrival, Seam.shift, noShift s hs]
  have := L.cornerSection_jump s 0 0 0 ⟨le_rfl, rotPos.le⟩ (by intro; norm_num) (h s hs)
  rwa [ha] at this

end Yamabe.Surgery.Holonomy

/-!
## Exterior facts

We are in `blockManifold`, looking at the exterior: complement of the two original cores.
This section puts points into the exterior. The assembly will transport the set
along markings and use these facts just in `blockManifold`.
-/

namespace Yamabe.Surgery.Holonomy

open Set Drilling ArcTorus CornerCoord BlockPoint

private def torus : Set blockManifold :=
  capped 1 exceptionalChart.raw '' {w | w.1 = 0}

private def exterior : Set blockManifold :=
  coreTorusᶜ ∩ torusᶜ

private theorem to_raw (w : AmbientCapPoint) :
    ∃ z : AmbientCapPoint, capped 1 exceptionalChart.raw w = exceptionalChart (rectangularCoordinates z) ∧ ‖z.1‖ = ‖w.1‖ := by
  refine ⟨_, rfl, ?_⟩
  rw [norm_halfBack, abs_one, one_mul]

private theorem torus_subset : torus ⊆ exceptionalChart '' {x | OnCore x} := by
  rintro _ ⟨w, (hw : w.1 = 0), rfl⟩
  obtain ⟨z, hz, hn⟩ := to_raw w
  have h0 : z.1 = 0 := norm_eq_zero.mp (by rw [hn, hw, norm_zero])
  exact ⟨rectangularCoordinates z, show OnCore _ by simp [OnCore, rectangularCoordinates, h0], hz.symm⟩

private theorem separate {x : CornerCoord} (hx : x ∈ box radius) :
    exceptionalChart x ∉ tube '' zone :=
  tube_spec.exc_disjoint (Sector.fan_first 4) hx

private theorem arc_not_torus (z : Coord) (hz : z ∈ zone) : tube z ∉ torus := by
  intro h
  obtain ⟨x, (hx : OnCore x), he⟩ := torus_subset h
  exact separate (hx.mem_box tube_spec.pos) ⟨z, hz, he.symm⟩

private theorem axis_zone : axis ⊆ zone := by
  intro z hz
  exact ⟨by simpa [hz.1] using tube_spec.pos, by simpa [hz.2] using tube_spec.pos⟩

private theorem exterior_arc : MapsTo tube (zone \ axis) exterior := by
  intro z hz
  refine ⟨?_, arc_not_torus z hz.1⟩
  rintro ⟨v, hv, he⟩
  exact hz.2 (tube_spec.injective (axis_zone hv) hz.1 he ▸ hv)

private theorem exterior_corner (w : AmbientCapPoint) (hw : 0 < ‖w.1‖)
    (hw' : ‖w.1‖ < min exceptionalChart.width radius) :
    capped 1 exceptionalChart.raw w ∈ exterior := by
  obtain ⟨he, hr⟩ := lt_min_iff.mp hw'
  constructor
  · obtain ⟨z, hz, hn⟩ := to_raw w
    rw [hz]
    have hn' : ‖z.1‖ < radius := hn.trans_lt hr
    have hb : rectangularCoordinates z ∈ box radius :=
      ⟨(Complex.abs_re_le_norm _).trans_lt hn', (Complex.abs_im_le_norm _).trans_lt hn'⟩
    intro h
    exact separate hb (image_mono axis_zone h)
  · rintro ⟨v, (hv : v.1 = 0), eq⟩
    have hv' : ‖v.1‖ < exceptionalChart.width := by rw [hv, norm_zero]; exact exceptionalChart.pos
    have ht := exceptionalChart.cornerChart.capped zero_lt_one exceptionalChart.pos (one_mul _).le
    exact (norm_pos_iff.mp hw) (ht.inj hv' he eq ▸ hv)

private theorem torus_preimage {z : BlockPoint} (hz : z ∈ core) (h : blockMap z ∈ torus) :
    ∃ (s : Sector) (x : CornerCoord), s.fan = 4 ∧ OnCore x ∧ z = sectorMap s x :=
  (blockMap_mem_exceptionalChart_core hz).mp (torus_subset h)

-- Match the frame relations hypothesis: the open block stratum is in S and so are
-- the open seams away from the slit. Exclude the corner torus just by being
-- off the corner strata; exclude the arc core by the tube specification.
private theorem exterior_facts : ExteriorFacts exterior where
  inside z hz := by
    refine ⟨tube_spec.interior hz, ?_⟩
    intro h
    obtain ⟨s, x, _, hx, rfl⟩ := torus_preimage (interior_subset hz) h
    exact (firstFace_subset_frontier _ (sectorMap_onCore s hx).1).2 hz
  fst e he a x hx hedge := by
    have hz : firstMap e ((0, a), x) ∈ firstSingle e :=
      firstMap_mem_firstSingle _ rfl hx
    constructor
    · by_cases he' : e.cuff = 0
      · have aux : ∀ s : Seam, s ≠ ⟨false, 0⟩ → s.cuff = 0 → s = ⟨true, 0⟩ := by decide
        have := aux e he he'
        subst e
        intro h
        exact hedge rfl ((tube_spec.faceB hz).mp h)
      · exact tube_spec.face he' hz
    · intro h
      obtain ⟨s, y, _, hy, eq⟩ :=
        torus_preimage (firstFace_subset_core _ (firstSingle_subset _ hz)) h
      rw [eq] at hz
      exact (mem_firstSingle_iff.mp hz).2 _ (sectorMap_onCore s hy).2
  snd a x hx hedge := by
    have hz : secondMap ⟨false, 0⟩ ((0, a), x) ∈ secondSingle ⟨false, 0⟩ :=
      secondMap_mem_secondSingle _ rfl hx
    refine ⟨fun h => hedge ((tube_spec.faceA hz).mp h), ?_⟩
    intro h
    obtain ⟨s, y, _, hy, eq⟩ :=
      torus_preimage (secondFace_subset_core _ (secondSingle_subset _ hz)) h
    rw [eq] at hz
    exact (mem_secondSingle_iff.mp hz).2 _ (sectorMap_onCore s hy).1

private theorem exterior_vertex (s : Sector) (hs : ordinary s) :
    cornerMap s ((0, 0), 0, 0) ∈ exterior := by
  rw [cornerMap, AddCircle.coe_zero]
  refine ⟨tube_spec.sector_zero s, ?_⟩
  intro h
  have h0 : OnCore 0 := ⟨rfl, rfl⟩
  obtain ⟨t, x, ht, hx, eq⟩ :=
    torus_preimage (firstFace_subset_core _ (sectorMap_onCore s h0).1) h
  have hw := exceptionalChart.pos.trans_le exceptionalChart_width_le
  have he := ((sectorMap_injective s t (h0.mem_box hw) (hx.mem_box hw)).mp eq).1
  subst t
  have aux : ∀ s : Sector, ordinary s → s.fan ≠ 4 := by decide
  exact aux s hs ht

end Yamabe.Surgery.Holonomy

/-!
## Simple connectivity and recognition

Work in `blockManifold` to read off all flat holonomy by the frame relations, but assuming
pullbacks across both twisted tubes extend. This kills all such holonomy
by the weight relations. Thus the simple connectivity criterion for
the twice surgered manifold applies.
-/

namespace Yamabe.Surgery.Holonomy

open ExceptionalCap DiscreteConnection Drilling

variable (j : ℕ)

/-- The second surgery's tube expressed in the marking by `blockManifold`. -/
private theorem tube (x : AmbientCapPoint) :
    (surgery j).tube x = ArcTorus.operation.mark (capped 1 exceptionalChart.raw x) :=
  rfl

private theorem corner_core (x : blockManifold) :
    ArcTorus.operation.mark x ∈ (surgery j).core ↔ x ∈ torus := by
  constructor
  · rintro ⟨w, hw, h⟩
    rw [tube] at h
    exact ⟨w, hw, ArcTorus.operation.mark.injective h⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, tube j w⟩

public theorem simplyConnected_filling : SimplyConnectedSpace (filledManifold j) := by
  let := euler_connected j
  refine TorusSurgery.simply_after_two
    ArcTorus.surgery_good ArcTorus.operation.isMarking TorusSurgery.thin_arc
    (surgery_good j) (operation j).isMarking TorusSurgery.thin_corner
    (fun z hz h => arc_not_torus z hz ((corner_core j _).mp h))
    exterior ?_ ?_
  · ext x
    change (x ∉ ArcTorus.coreTorus ∧ x ∉ torus) ↔
      (x ∉ ArcTorus.coreTorus ∧ ArcTorus.operation.mark x ∉ (surgery j).core)
    rw [corner_core]
  · intro G _ A hext harc hcorner
    have heq : (ArcTorus.operation.mark.symm ∘ (surgery j).tube ∘ (surgery j).twist) =
        (capped 1 exceptionalChart.raw ∘ cornerTwist j) := by
      funext x
      rw [Function.comp_apply, Function.comp_apply, tube, Equiv.symm_apply_apply]
      rfl
    rw [heq] at hcorner
    obtain ⟨L⟩ := exists_pathRelations exterior_facts hext
    have hr : L.toWeights.Relations j := {
      fiber := fiber_relation L
      base := base_relation L
      vertex := exists_vertex_labels L exterior_vertex
      arc := Join.arc_relation L exterior_arc harc
      corner := Quarter.corner_relation j L arcFillingChart.pos exterior_corner hcorner
    }
    obtain ⟨h1, h2, h3⟩ := hr.trivial
    exact L.solve h1 h2 h3

end Yamabe.Surgery.Holonomy

end

end OAI
