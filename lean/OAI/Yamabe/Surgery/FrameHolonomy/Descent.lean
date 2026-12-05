module

public import OAI.Yamabe.Surgery.Holonomy.PresentationData
import OAI.Yamabe.Surgery.BlockPoint.SeamStep
import OAI.Yamabe.Surgery.Seam.Rotation
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Surgery.FrameHolonomy.SeamCrossings
import OAI.Yamabe.Surgery.BlockPoint.Topology

namespace OAI

/-!
# Horizontal sections, III: descent and assembly

To finish the abstract analysis, we prove the existence of a global
horizontal frame given triviality of all weights; for this we require
a `Clutch`, or quotient model. Finally we apply the analysis to the
concrete block gluings.
-/

noncomputable section

set_option autoImplicit false

namespace Yamabe.Surgery.FrameHolonomy

open Filter Set Topology

/-!
## Horizontal descent through a compact quotient
-/

section Descent

open DiscreteConnection

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [Group G]

/-- Suppose a compact domain maps onto a Hausdorff space, fibers generated
by `step`. A horizontal frame over this plot (on the pullback of `S`)
descends if it is invariant under `step`. -/
theorem descend {D : Set Y} {q : Y → X} (hD : IsCompact D)
    (hq : ContinuousOn q D) (hs : ∀ x, ∃ y ∈ D, q y = x)
    (step : Y → Y → Prop)
    (hfib : ∀ y ∈ D, ∀ z ∈ D, q y = q z → Relation.EqvGen step y z)
    {A : X → X → G} {S : Set X} {p : Y → G}
    (hp : Horizontal (pull A q) (D ∩ q ⁻¹' S) p)
    (hstep : ∀ y z, step y z → q y = q z ∧ (q y ∈ S → p y = p z)) :
    ∃ g, Horizontal A S g := by
  have he y z (h : Relation.EqvGen step y z) :
      q y = q z ∧ (q y ∈ S → p y = p z) := by
    induction h with
    | rel _ _ h => exact hstep _ _ h
    | refl => exact ⟨rfl, fun _ => rfl⟩
    | symm _ _ _ ih =>
      exact ⟨ih.1.symm, fun hz => (ih.2 (ih.1.symm ▸ hz)).symm⟩
    | trans _ _ _ _ _ ih ij =>
      exact ⟨ih.1.trans ij.1, fun hy => (ih.2 hy).trans (ij.2 (ih.1 ▸ hy))⟩
  choose r hr qr using hs
  let g (x : X) := p (r x)
  refine ⟨g, fun x hx => ?_⟩
  let U := interior {z : Y | z ∈ D ∩ q ⁻¹' S → g x * A x (q z) = p z}
  have hc : IsClosed (q '' (D \ U)) :=
    ((hD.diff isOpen_interior).image_of_continuousOn (hq.mono sdiff_subset)).isClosed
  have hn : x ∉ q '' (D \ U) := by
    rintro ⟨y, ⟨hy, hny⟩, hyx⟩
    have hys : q y ∈ S := hyx.symm ▸ hx
    have hpy : p y = g x :=
      (he _ _ (hfib y hy (r x) (hr x) (hyx.trans (qr x).symm))).2 hys
    apply hny
    apply mem_interior_iff_mem_nhds.mpr
    refine (eventually_nhdsWithin_iff.mp (hp y ⟨hy, hys⟩)).mono fun z hz hz' => ?_
    rw [← hpy, ← hyx]
    exact hz hz'
  have hv : ∀ᶠ t in 𝓝[S] x, t ∉ q '' (D \ U) :=
    mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds hn)
  filter_upwards [hv, self_mem_nhdsWithin] with t hnt ht
  have hrt : r t ∈ U := by
    by_contra h
    exact hnt ⟨r t, ⟨hr t, h⟩, qr t⟩
  have hts : q (r t) ∈ S := by rwa [qr]
  have ht' := interior_subset hrt ⟨hr t, hts⟩
  rw [qr] at ht'
  exact ht'

end Descent

/-!
## Descending the frames

When the weights are trivial, glue the frames into a single horizontal
section on the exterior in the quotient. We assume now the quotient model
(`Clutch`).
-/

section Quilt

open DiscreteConnection BlockPoint

variable {X : Type} [TopologicalSpace X]

namespace QuotientMaps

variable (R : QuotientMaps X)

def q (z : BlockPoint) : X := R.proj z.block z.coordinates

end QuotientMaps

def markSource (e : Seam) : BlockPoint := mk e.block (source e 0 basepoint)

def markTarget (e : Seam) : BlockPoint :=
  mk e.dst.block (target e (aw e 0 basepoint) (e.iso basepoint))

def link (move : Seam → BlockPoint → BlockPoint) (x y : BlockPoint) : Prop :=
  ∃ e, x ∈ firstFace e ∧ move e x = y

structure Clutch (R : QuotientMaps X) where
  move : Seam → BlockPoint → BlockPoint
  cont (e) : ContinuousOn (move e) (firstFace e)
  bij (e) : BijOn (move e) (firstFace e) (secondFace e.dst)
  eq (e x) : x ∈ firstFace e → R.q (move e x) = R.q x
  mark (e) : move e (markSource e) = markTarget e
  q_continuous : ContinuousOn R.q core
  q_surjective (x) : ∃ z ∈ core, R.q z = x
  fiber : ∀ x ∈ core, ∀ y ∈ core, R.q x = R.q y → Relation.EqvGen (link move) x y

/-! ### Connectivity of the restricted faces -/

private theorem preimage_connection {Y Z : Type} [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z] {s s' : Set Y} {t t' : Set Z} {f : Y → Z}
    (hs : IsCompact s) (hc : ContinuousOn f s) (hb : BijOn f s t)
    (he : ∀ x ∈ s, f x ∈ t' ↔ x ∈ s') (ht : IsPreconnected (t ∩ t')) :
    IsPreconnected (s ∩ s') := by
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let g (x : s) := f x
  have hi : Function.Injective g :=
    fun x y h => Subtype.ext (hb.injOn x.2 y.2 h)
  have hp : IsPreconnected (g ⁻¹' (t ∩ t')) := by
    apply ht.preimage_of_isClosedMap hi hc.domRestrict.isClosedMap
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hb.surjOn hy.1
    exact ⟨⟨x, hx⟩, rfl⟩
  have eqn : s ∩ s' = Subtype.val '' (g ⁻¹' (t ∩ t')) := by
    apply Subset.antisymm
    · exact fun x h => ⟨⟨x, h.1⟩, ⟨hb.mapsTo h.1, (he x h.1).mpr h.2⟩, rfl⟩
    · rintro _ ⟨x, h, rfl⟩
      exact ⟨x.2, (he _ x.2).mp h.2⟩
  rw [eqn]
  exact hp.image _ continuous_subtype_val.continuousOn

/-- For either face chart, density of healthy bases. -/
private theorem face_connection (f : CollarProduct → BlockPoint) (s : Set BlockPoint)
    (hc : Continuous fun z : ℝ × Pants => f ((0, z.1), z.2))
    (hm : ∀ a : ℝ, ∀ x ∈ coreOffEdge, f ((0, a), x) ∈ s) :
    IsPreconnected (f '' {x | x.1.1 = 0 ∧ x.2 ∈ Pants.core} ∩ s) := by
  have hp := (isPreconnected_univ.prod isPreconnected_coreOffEdge).image _ hc.continuousOn
  apply hp.subset_closure
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨_, ⟨rfl, interior_subset hz.2.1⟩, rfl⟩, hm _ _ hz.2⟩
  · rintro _ ⟨⟨⟨⟨p, t⟩, x⟩, ⟨h, hx⟩, rfl⟩, -⟩
    change p = 0 at h
    subst p
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective t
    have ht : (a, x) ∈ closure (univ ×ˢ coreOffEdge) := by
      rw [closure_prod_eq, closure_univ]
      exact ⟨trivial, coreOffEdge_dense hx⟩
    exact mem_closure_image hc.continuousAt ht

private theorem cuffZero_continuous (i : Fin 3) :
    Continuous fun z : ℝ × Pants => Pants.cuff i (0, z.1) :=
  (continuousOn_ribbon i).comp_continuous
    (continuous_const.prodMk continuous_fst) (fun _ => ribbon_zero _)

variable {R : QuotientMaps X}

theorem Clutch.connection (K : Clutch R) (e : Seam) :
    IsPreconnected (firstFace e ∩ R.q ⁻¹' R.S) := by
  by_cases he : e = ⟨false, 0⟩
  · apply preimage_connection (t' := R.q ⁻¹' R.S)
      (isCompact_firstFace e) (K.cont e) (K.bij e)
    · intro x hx
      simp only [mem_preimage, K.eq e x hx]
    · apply face_connection
      · exact (continuous_mk _).comp (continuous_snd.prodMk (cuffZero_continuous _))
      · subst e
        exact fun a x hx => R.snd a x hx.1 hx.2
  · apply face_connection
    · exact (continuous_mk _).comp ((cuffZero_continuous _).prodMk continuous_snd)
    · exact fun a x hx => R.fst e a x he hx.1 (fun _ => hx.2)

/-! ### Gluing -/

variable {G : Type} [Group G] {A : X → X → G}

omit [TopologicalSpace X] in
/-- Change of plot. -/
private theorem horizontal_rename {Y : Type} [TopologicalSpace Y] {u : Set Y}
    {f g : Y → X} {p r : Y → G}
    (hp : Horizontal (pull A f) u p) (he : EqOn f g u) (hr : EqOn p r u) :
    Horizontal (pull A g) u r := by
  intro x hx
  filter_upwards [hp x hx, self_mem_nhdsWithin] with y hy hy'
  simpa only [pull, he hx, he hy', hr hx, hr hy'] using hy

namespace BlockSections

variable (L : BlockSections R A)

def patch (z : BlockPoint) : G := (L.sections z.block).sewn z.coordinates

variable (hp : ∀ b, (L.sections b).HasTrivialHolonomies)

include hp

theorem horizontal_patch : Horizontal (pull A R.q) (core ∩ R.q ⁻¹' R.S) L.patch := by
  apply horizontal_cover (fun b => {z | z.block = b})
  · exact fun _ => isClosed_eq continuous_block continuous_const
  · exact fun z _ => ⟨z.block, rfl⟩
  · intro b
    apply horizontal_rename (f := R.proj b ∘ coordinates)
      (p := (L.sections b).sewn ∘ coordinates)
    · exact ((L.sections b).horizontal_sewn (hp b)).pull continuous_coordinates.continuousOn
        (fun z hz => (show z.block = b from hz.2) ▸ hz.1)
    · exact fun z hz => by rw [← show z.block = b from hz.2]; rfl
    · exact fun z hz => by rw [← show z.block = b from hz.2]; rfl

theorem patch_mark (e : Seam) :
    L.patch (markSource e) = L.seam e * L.patch (markTarget e) := by
  have hm := R.aw_mem e 0 basepoint_mem
  have hf := (L.sections e.block).sewn_firstSection (hp _) e.cuff false (0, 0) basepoint (ribbon_zero _)
    basepoint_mem.1.1.2 hm.1
  have hg := (L.sections e.dst.block).sewn_secondSection (hp _) e.dst.cuff e.flip (e.iso basepoint)
    (0, aw e 0 basepoint) (iso_side e basepoint_mem) (ribbon_zero _) hm.2
  rw [L.aw_jump e 0 basepoint_mem, ← hg] at hf
  exact hf

theorem patch_move (K : Clutch R) (e : Seam) (he : L.seam e = 1) :
    EqOn L.patch (L.patch ∘ K.move e) (firstFace e ∩ R.q ⁻¹' R.S) := by
  let u := firstFace e ∩ R.q ⁻¹' R.S
  have hf : Horizontal (pull A R.q) u L.patch :=
    (L.horizontal_patch hp).mono (fun _ h => ⟨firstFace_subset_core e h.1, h.2⟩)
  have hg : Horizontal (pull A R.q) u (L.patch ∘ K.move e) := by
    refine horizontal_rename (f := R.q ∘ K.move e) ?_ ?_ (fun _ _ => rfl)
    · apply (L.horizontal_patch hp).pull ((K.cont e).mono inter_subset_left)
      intro z hz
      exact ⟨secondFace_subset_core _ ((K.bij e).mapsTo hz.1),
        show R.q (K.move e z) ∈ R.S by rw [K.eq e z hz.1]; exact hz.2⟩
    · exact fun z hz => K.eq e z hz.1
  have hs := (R.aw_mem e 0 basepoint_mem).1
  have hm : markSource e ∈ u :=
    ⟨⟨((0, (0:ℝ)), basepoint), ⟨rfl, hs.1.2⟩, rfl⟩, hs.2⟩
  apply hf.eqOn hg (K.connection e) hm
  rw [Function.comp_apply, K.mark, L.patch_mark hp, he, one_mul]

theorem solve [T2Space X] (K : Clutch R) (he : ∀ e, L.seam e = 1) :
    ∃ p, Horizontal A R.S p := by
  apply descend isCompact_core K.q_continuous K.q_surjective _ K.fiber (L.horizontal_patch hp)
  rintro x _ ⟨e, hx, rfl⟩
  exact ⟨(K.eq e x hx).symm, fun h => L.patch_move hp K e (he e) ⟨hx, h⟩⟩

end BlockSections

end Quilt

/-!
## The actual seam formulas

Lifted angles on both ranges agree, not just modulo integers,
when we pass from the awning into a collar via its launch point.
-/

open DiscreteConnection BlockPoint Holonomy
open Pants (cuffL mark boundary)
open Seam (rotHi)
open Klein (width)

theorem destFiber_eq (e : Seam) (j : Fin 3) (a b : ℝ) :
    destFiber e j a b = -(e.sign : ℝ) * (a + (e.twist j * b + e.shift j)) := by
  rw [destFiber, ← add_assoc, mul_add _ (a + _), e.sign_shift]

theorem coe_int_mul (n : ℤ) (a : ℝ) :
    ((n*a : ℝ) : UnitAddCircle) = n • (a : UnitAddCircle) := by
  rw [← zsmul_eq_mul, AddCircle.coe_zsmul]

theorem iso_rot_base (e : Seam) (j : Fin 3) (q b : ℝ) (hq : |q| < width) :
    e.rot (e.iso (cuffL j (q, b))) = cuffL (e.perm j) (q, destBase e j q b) := by
  rw [cuffL, e.iso_cuff j hq, e.rot_cuff _ hq, cuffL]
  congr 2
  simp only [destBase, drift, AddCircle.coe_add, AddCircle.coe_sub, coe_int_mul]
  rw [← add_sub_assoc, sub_add_eq_add_sub]

theorem rot_off (e : Seam) {x : Pants} (hx : x ∈ thick rotHi) :
    e.rot (e.iso x) = e.iso x := by
  apply e.rot_eq_self
  rw [e.boundary_iso, boundary, Finset.le_inf'_iff]
  exact fun i _ => hx.2 i

theorem abs_hi : |rotHi| < width := by
  rw [abs_of_pos hi_pos]
  exact hi_width

theorem signs : Signs where
  alpha_continuous e := e.continuous_alphaLift.continuousOn
  drift_continuous e j := (e.contDiff_rotAdd _).continuous.sub continuous_const
  drift_zero e j q hq := sub_eq_zero.mpr (e.rotAdd_of_lo _ hq.2)
  fiber_launch e j a := by
    rw [destFiber_eq, aw, launch, cuffL, e.alphaLift_cuff j abs_hi (by simp)]
  base_launch e j := by
    rw [destBase, drift, e.rotAdd_of_hi _ le_rfl, Seam.rotFinal,
      Equiv.symm_apply_apply]
    ring
  iso_launch e j := by
    rw [← rot_off e (launch_thick hi_pos hi_width j)]
    exact iso_rot_base e j rotHi _ abs_hi

theorem step_source (e : Seam) (a : ℝ) (x : Pants) :
    step e (mk e.block (source e a x)) =
      secondMap e.dst ((0, (-e.sign) • ((a : UnitAddCircle) + e.alpha x)),
        e.rot (e.iso x)) := by
  change step e (firstMap e ((0, a), x)) = _
  rw [step_firstMap e (by simpa using Klein.width_pos), seam_zero]

theorem step_aw (e : Seam) (a : ℝ) {x : Pants} (hx : x ∈ thick rotHi) :
    step e (mk e.block (source e a x)) =
      mk e.dst.block (target e (aw e a x) (e.iso x)) := by
  rw [step_source, rot_off e hx]
  have hf : (aw e a x : UnitAddCircle) = (-e.sign) • ((a : UnitAddCircle) + e.alpha x) := by
    rw [aw, ← Int.cast_neg, coe_int_mul, AddCircle.coe_add, e.coe_alphaLift hx.1.1.2]
  rw [← hf]
  rfl

theorem step_collar (e : Seam) (j : Fin 3) (a q b : ℝ) (hq : |q| < width) :
    step e (mk e.block (source e a (cuffL j (q, b)))) =
      mk e.dst.block (target e (destFiber e j a b) (cuffL (e.perm j) (q, destBase e j q b))) := by
  rw [step_source, iso_rot_base e j q b hq]
  have hf : (destFiber e j a b : UnitAddCircle) =
      (-e.sign) • ((a : UnitAddCircle) + e.alpha (cuffL j (q, b))) := by
    rw [destFiber_eq, ← Int.cast_neg, coe_int_mul, AddCircle.coe_add, AddCircle.coe_add,
      coe_int_mul, cuffL, e.alpha_cuff j hq]
  rw [← hf]
  rfl

/-!
## Realizing the scene
-/

theorem block_continuous : ContinuousOn blockMap core :=
  fun _ h => (localDiffeomorphismAt_blockMap h).continuousAt.continuousWithinAt

theorem block_eq {e : Seam} {z : BlockPoint} (hz : z ∈ firstFace e) :
    blockMap (step e z) = blockMap z :=
  (blockMap_step hz).self_of_nhds

theorem block_source (e : Seam) (a : ℝ) {x : Pants} (hx : x ∈ Pants.core) :
    blockMap (mk e.block (source e a x)) = blockMap (step e (mk e.block (source e a x))) :=
  (block_eq ⟨((0, a), x), ⟨rfl, hx⟩, rfl⟩).symm

variable {S : Set blockManifold} (hS : ExteriorFacts S)

def scene (hS : ExteriorFacts S) : QuotientMaps blockManifold where
  proj b z := blockMap (mk b z)
  S := S
  proj_continuous b := block_continuous.comp (continuous_mk b).continuousOn (fun _ h => h)
  inside _ _ h := hS.inside _ (mem_interior.mpr h)
  fst e a x he := hS.fst e he a x
  snd a x := hS.snd a x
  signs := signs
  aw_eq e a x hx := by
    rw [block_source e a (interior_subset hx.1.1.1), step_aw e a hx]
  collar_eq e j a q b hq := by
    have hr : (q, b) ∈ ribbon := hq
    rw [block_source e a (ribbon_core j hr), step_collar e j a q b (ribbon_width hr)]

def clutch : Clutch (scene hS) where
  move := step
  cont _ _ hz := (invLocalDiffeomorphismAt_step hz).smoothAt.continuousAt.continuousWithinAt
  bij e := by
    have h : InvOn (stepInv e) (step e) (firstFace e) (secondFace e.dst) :=
      ⟨fun _ hx => (invLocalDiffeomorphismAt_step hx).left.self_of_nhds,
        fun _ hx => (invLocalDiffeomorphismAt_stepInv hx).left.self_of_nhds⟩
    exact h.bijOn (mapsTo_step e) (mapsTo_stepInv e)
  eq _ _ h := block_eq h
  mark e := step_aw e 0 basepoint_mem
  q_continuous := block_continuous
  q_surjective := blockMap_surjective
  fiber _ hx _ hy := (blockMap_eq_iff hx hy).mp

/-!
## The path presentation
-/

variable {G : Type} [Group G] {A : blockManifold → blockManifold → G}

def assemble (K : Clutch (scene hS)) (L : BlockSections (scene hS) A)
    (ht : L.seam ⟨false, 1⟩ = 1) : PathRelations A S where
  toWeights := L.weights ht
  cornerSection s z := (L.sections s.edge.block).cornerSection s.edge.cuff s.cuff z.1 z.2
  firstSection e z := (L.sections e.block).firstSection e.cuff false z.1 z.2
  secondSection e z := (L.sections e.block).secondSection e.cuff false z.1 z.2
  cornerSection_hor s := (L.sections s.edge.block).horizontal_cornerSection s.edge.cuff s.cuff _ _
    continuousOn_fst continuousOn_snd (fun _ hz =>
      ⟨hz.1.1, hz.1.2, ⟨ribbon_core _ hz.1.1, ribbon_core _ hz.1.2⟩, hz.2⟩)
  firstSection_hor e := (L.sections e.block).horizontal_firstSection e.cuff false _ _
    continuousOn_fst continuousOn_snd (fun _ hz =>
      ⟨hz.1.1, hz.1.2.2, ⟨ribbon_core _ hz.1.1, hz.1.2.1⟩, hz.2⟩)
  secondSection_hor e := (L.sections e.block).horizontal_secondSection e.cuff false _ _
    continuousOn_fst continuousOn_snd (fun _ hz =>
      ⟨hz.1.1.2, hz.1.2, ⟨hz.1.1.1, ribbon_core _ hz.1.2⟩, hz.2⟩)
  cornerSection_period s := (L.sections s.edge.block).cornerSection_period s.edge.cuff s.cuff
  cornerSection_eq_firstSection s := (L.sections s.edge.block).cornerSection_firstSection s.edge.cuff s.cuff
  cornerSection_eq_secondSection s := (L.sections s.edge.block).cornerSection_secondSection s.edge.cuff s.cuff
  cornerSection_arrival s := (scene hS).cornerSection_arrival s.edge s.cuff
  cornerSection_mem s a q b hq ha := (scene hS).cornerSection_mem s.edge s.cuff a q b hq
    (fun h => ha (slit_true h))
  cornerSection_jump s a q b hq ha hs := by
    rw [← L.jump_eq ht]
    exact L.cornerSection_jump s.edge s.cuff a q b hq (fun h => ha (slit_true h)) hs
  solve hf hs := L.solve (L.plain_of_weights ht hf hs) K

include hS in
public theorem exists_pathRelations_aux (hA : Flat A S) : Nonempty (PathRelations A S) := by
  obtain ⟨L, ht⟩ := BlockSections.exists_normalized (scene hS) hA
  exact ⟨assemble hS (clutch hS) L ht⟩

end Yamabe.Surgery.FrameHolonomy

end

end OAI
