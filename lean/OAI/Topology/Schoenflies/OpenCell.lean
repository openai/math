import OAI.Topology.Schoenflies.Double

/-!
If the double along a spherical collar is homeomorphic to the four-sphere, the interior of either
copy is homeomorphic to Euclidean four-space.
-/

/-! ## The open sides of the double -/

namespace OAI.Topology.Schoenflies.Double

open _root_.Topology Filter Set Function TopologicalSpace

abbrev E4 := EuclideanSpace ℝ (Fin 4)

abbrev punctured {Y : Type*} (y : Y) : Set Y := {y}ᶜ

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private abbrev S4 := PuncturedSphere.Sphere₄

private theorem punctured_homeomorphic_euclidean (y : Y) (h : Nonempty (Y ≃ₜ S4)) :
    Nonempty ((punctured y)≃ₜE4) := by
 obtain ⟨e⟩ := h
 exact ⟨(e.subtype (fun z => by simp [punctured])).trans (PuncturedSphere.stereographicHomeomorph
       (e y))⟩

namespace CollapseMap
variable {b a t : Y} (c : CollapseMap X Y ({b, a} : Set Y))
variable (n : t ∉ ({b, a} : Set Y)) (e : X) (v : c.f e = t)
include n v

private lemma preimage_punctured : c.f ⁻¹' punctured t = punctured e := by
 ext x; constructor
 · intro u h; exact u ((show x = e from h) ▸ v)
 intro u s
 exact u (c.inj_off _ _ ((show c.f x = t from s).trans v.symm) ((show c.f x = t from s) ▸ n))

omit v in
private lemma second_mem_punctured (_v : c.f e = t) : b ∈ punctured t :=
  fun k => n ((show b = t from k) ▸ mem_insert _ _)

omit v in
private lemma first_mem_punctured (_v : c.f e = t) : a ∈ punctured t :=
  fun k => n ((show a = t from k) ▸ mem_insert_of_mem _ (mem_singleton _))

def punctureMap : (punctured e) → (punctured t) :=
  fun x => ⟨c.f x.val, mem_preimage.mp ((c.preimage_punctured n e v).symm ▸ x.prop)⟩

private def punctureHomeomorph : (punctured e) ≃ₜ (c.f ⁻¹' punctured t) :=
  Homeomorph.setCongr (c.preimage_punctured n e v).symm

private def puncture :
    CollapseMap (punctured e) (punctured t) {⟨b, second_mem_punctured c n e v⟩,
        ⟨a, first_mem_punctured c n e v⟩} where
 f := c.punctureMap n e v
 surjective x := by
   obtain ⟨y, h⟩ := c.surjective x.val
   exact ⟨⟨y, c.preimage_punctured n e v ▸ (mem_preimage.mpr (h ▸ x.prop))⟩, Subtype.ext h⟩
 proper := by
   change IsProperMap ((punctured t).restrictPreimage c.f ∘ (c.punctureHomeomorph n e v))
   refine (c.proper.restrictPreimage _).comp (c.punctureHomeomorph n e v).isProperMap
 inj_off x x' u z := Subtype.ext (c.inj_off _ _ (congrArg Subtype.val u) (fun w => z (by
   rcases (mem_insert_iff.mp w) with h|h
   · exact mem_insert_iff.mpr (Or.inl (Subtype.ext h))
   exact mem_insert_iff.mpr (Or.inr (Subtype.ext h)))))

variable {e} {c}
variable [T2Space X] [T2Space Y]

include n v
private theorem exists_cell_of_spheres (d : Nonempty (X≃ₜ S4)) (h : Nonempty (Y≃ₜ S4)) (g : a ≠ b)
    (W : Set X) (o : IsOpen W) (x : c.fiber a ⊆ W) :
    ∃ j : E4 → X, IsOpenEmbedding j ∧ c.fiber a ⊆ range j ∧ range j ⊆ W := by
 obtain ⟨f⟩ := punctured_homeomorphic_euclidean e d
 obtain ⟨l⟩ := punctured_homeomorphic_euclidean t h
 let A := c.puncture n e v
 obtain ⟨F, u, q, v'⟩ :=
   hasCellBetween_pair f l.isOpenEmbedding ⟨a, first_mem_punctured c n e v⟩
     ⟨b, second_mem_punctured c n e v⟩ A (fun s => g (congrArg Subtype.val s)) (Subtype.val ⁻¹' W)
    (o.preimage continuous_subtype_val) (fun _ y => x (congrArg Subtype.val (A.mem_fiber .. |>.mp y)))
 refine ⟨Subtype.val ∘ F, isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp u,
   fun y b => ?_, fun _ k => ?_⟩
 have : y ∈ punctured e := by
   intro m; apply first_mem_punctured c n e v; exact (c.mem_fiber .. |>.mp b).symm.trans ((show y = e from m) ▸ v)
 obtain ⟨z, k⟩ :=
   q (A.mem_fiber (⟨y, this⟩ : punctured e) ..|>.mpr (Subtype.ext (c.mem_fiber ..|>.mp b)))
 exact ⟨z, congrArg Subtype.val k⟩
 rcases k with ⟨z, rfl⟩; exact v' (mem_range_self _)

end CollapseMap

variable {e : SphericalCollar X E4} {q : Gluing e Y}
noncomputable section
variable [T2Space Y] [CompactSpace X]
open RadialCollapse

private abbrev northPole := @OnePoint.infty E4

private abbrev southPole := OnePoint.some (0 : E4)

theorem interior_homeomorphic_euclidean (q : Gluing e Y) (b : Nonempty (Y≃ₜ S4)) :
    Nonempty (((e.boundaryᶜ : Set X) : Type _)≃ₜE4) := by
 let : T2Space X := q.closedEmbedding_left.toIsEmbedding.t2Space
 let L : (e.boundaryᶜ : Set X)≃ₜ (q.leftInterior : Set Y) :=
   q.closedEmbedding_left.toIsEmbedding.homeomorphImage _
 have oi : IsOpenEmbedding ((q.left ∘ Subtype.val) : (e.boundaryᶜ : Set X)→ Y) := by
   have h : IsOpen q.leftInterior :=
     q.leftInterior_eq_compl ▸ q.closedEmbedding_right.isClosed_range.isOpen_compl
   exact h.isOpenEmbedding_subtypeVal.comp L.isOpenEmbedding
 let P := b.some
 let : SecondCountableTopology ((e.boundaryᶜ : Set X) : Type _) :=
   (P.isOpenEmbedding.comp oi).toIsEmbedding.toIsInducing.secondCountableTopology
 let : LocallyCompactSpace ((e.boundaryᶜ : Set X) : Type _) :=
   (P.isOpenEmbedding.comp oi).locallyCompactSpace
 apply OpenCell.nonempty_homeomorph_of_engulfing
 intro K h
 have hp := h.image continuous_subtype_val
 obtain ⟨u, p, v⟩ := e.exists_disjoint_segment _ hp (by rintro _ w ⟨x, k, rfl⟩; exact x.prop w)
 let : Nonempty (UnitSphere E4) :=
   nonempty_subtype.mpr (NormedSpace.sphere_nonempty.mpr zero_le_one)
 obtain ⟨c, n, F, C⟩ := q.exists_collapseMap p
 let a : UnitSphere E4 := Classical.arbitrary _
 let t := (OnePoint.some a.val)
 have m : t ∉ ({southPole, northPole} : Set (OnePoint E4)) := by
   intro v; rcases mem_insert_iff.mp v with h|k
   · exact (zero_ne_one : (0 : ℝ) ≠ 1) (by have y := norm_eq_one a; rwa [show a.val = 0 from OnePoint.coe_injective h, norm_zero] at y)
   exact OnePoint.coe_ne_infty _ k
 have o : IsOpen q.leftInterior :=
   q.leftInterior_eq_compl ▸ q.closedEmbedding_right.isClosed_range.isOpen_compl
 obtain ⟨j, gj, qj, pj⟩ :=
   CollapseMap.exists_cell_of_spheres m (F a) b ⟨onePointEquivSphereOfFinrankEq (by simp [E4])⟩
     (OnePoint.infty_ne_coe _) q.leftInterior o n
 let k : E4→ (e.boundaryᶜ : Set X) := L.symm ∘ fun x => ⟨j x, pj (mem_range_self _)⟩
 refine ⟨k, L.symm.isOpenEmbedding.comp (.of_comp _ o.isOpenEmbedding_subtypeVal gj),
     fun x hx => ?_⟩
 obtain ⟨i, H⟩ := qj (C x.val (fun a l => v a (l ▸ ⟨x, hx, rfl⟩)))
 exact ⟨i, L.symm_apply_eq.mpr (Subtype.ext H)⟩

end

end OAI.Topology.Schoenflies.Double

/-! ## Collars from Euclidean charts -/

namespace OAI.Topology.Schoenflies.Double

open _root_.Topology Filter Set Function Metric TopologicalSpace
open scoped ContDiff Manifold

structure EuclideanChart (X : Type*) [TopologicalSpace X] where
 f : E4 → X
 openEmbedding : IsOpenEmbedding f

variable {X : Type*} [TopologicalSpace X]
namespace EuclideanChart
variable (a : EuclideanChart X)
noncomputable section
abbrev puncturedDomain := punctured (a.f 0)

abbrev exterior := (a.f '' ball 0 1)ᶜ

abbrev boundary := a.f '' sphere 0 1

variable [T2Space X]

omit [T2Space X] in
theorem mem_exterior {x : E4} : a.f x ∈ a.exterior ↔ 1 ≤ ‖x‖ := by
  rw [exterior, mem_compl_iff, a.openEmbedding.injective.mem_set_image, mem_ball_zero_iff]; exact not_lt

omit [T2Space X] in
theorem isClosed_exterior : IsClosed a.exterior :=
  (a.openEmbedding.isOpenMap _ isOpen_ball).isClosed_compl

private def closedBallImage := a.f '' closedBall 0 1

private lemma isClosed_closedBallImage : IsClosed a.closedBallImage :=
  ((isCompact_closedBall (0 : E4) 1).image a.openEmbedding.continuous).isClosed

def inclusion : a.exterior → a.puncturedDomain :=
  fun x => ⟨x.val, fun h => x.prop ⟨0, mem_ball_self zero_lt_one, (show x.val = a.f 0 from h).symm⟩⟩

private abbrev unitExterior : Set E4 := {v|1≤‖v‖}

private def radialHomeomorph : (UnitSphere E4 × Ray)≃ₜ unitExterior where
 toFun x := ⟨ (1+x.2.val) • x.1.val, show 1 ≤ ‖(1+x.2.val) • x.1.val‖ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (add_nonneg zero_le_one x.2.prop), RadialCollapse.norm_eq_one, mul_one]; exact le_add_of_nonneg_right x.2.prop⟩
 invFun y := (RadialCollapse.direction (show 0 < ‖y.val‖ from zero_lt_one.trans_le y.prop), ⟨‖y.val‖-1, (show 0 ≤ ‖y.val‖-1 from sub_nonneg.mpr y.prop)⟩)
 left_inv x := by
   apply Prod.ext <;> apply Subtype.ext
   · change ‖(1+x.2.val) • x.1.val‖⁻¹ • (1+x.2.val) • x.1.val = x.1.val
     rw [norm_smul, Real.norm_eq_abs, abs_of_pos (add_pos_of_pos_of_nonneg zero_lt_one x.2.prop),
         RadialCollapse.norm_eq_one, mul_one,
       smul_smul, inv_mul_cancel₀ (add_pos_of_pos_of_nonneg zero_lt_one x.2.prop).ne', one_smul]
   change ‖_ • x.1.val‖ -1 = x.2.val
   rw [norm_smul, Real.norm_eq_abs, abs_of_pos (add_pos_of_pos_of_nonneg zero_lt_one x.2.prop), RadialCollapse.norm_eq_one]; ring
 right_inv y := by
   apply Subtype.ext
   change (1+(‖y.val‖-1)) • ‖y.val‖⁻¹ • y.val = y.val
   rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ (zero_lt_one.trans_le (show 1 ≤
           ‖_‖ from y.prop)).ne', one_smul]
 continuous_toFun:= by fun_prop
 continuous_invFun := by
   apply Continuous.prodMk
   · unfold RadialCollapse.direction; fun_prop (disch := intro x; exact (zero_lt_one.trans_le (show 1 ≤ ‖_‖ from x.prop)).ne')
   apply Continuous.subtype_mk; fun_prop

private def restrictExterior : unitExterior→ a.exterior :=
  fun x => ⟨a.f x.val, a.mem_exterior.mpr x.prop⟩

set_option backward.isDefEq.respectTransparency false in
omit [T2Space X] in
private lemma isOpenEmbedding_restrictExterior : IsOpenEmbedding a.restrictExterior := by
 have h : IsEmbedding a.restrictExterior :=
   (a.openEmbedding.isEmbedding.comp (IsEmbedding.subtypeVal (p := unitExterior))).codRestrict _ _
 refine ⟨h, ?_⟩
 rw [show range a.restrictExterior = Subtype.val ⁻¹' (range a.f) from by
       ext x; constructor; rintro ⟨x, rfl⟩; exact ⟨x.val, rfl⟩
       rintro ⟨y, h⟩; exact ⟨⟨y, a.mem_exterior.mp (h ▸ x.prop)⟩, Subtype.ext h⟩]
 exact a.openEmbedding.isOpen_range.preimage continuous_subtype_val

def collar : SphericalCollar a.exterior E4 :=
  ⟨_, a.isOpenEmbedding_restrictExterior.comp radialHomeomorph.isOpenEmbedding⟩

omit [T2Space X] in
theorem collar_boundary : a.collar.boundary = Subtype.val ⁻¹' a.boundary := by
 have l (x : UnitSphere E4) : (a.collar.parametrize (collarStart E4 x)).val = a.f x.val := by
    change a.f ((1+(0 : ℝ)) • x.val) = _; rw [add_zero, one_smul]
 ext x
 constructor; rintro ⟨v, rfl⟩
 change (a.collar.parametrize (collarStart E4 v)).val ∈ a.boundary; rw [l]; exact mem_image_of_mem _ v.prop
 rintro ⟨y, h, e⟩
 exact ⟨⟨y, h⟩, Subtype.ext ((l _).trans e)⟩

omit [T2Space X] in
private lemma interior_eq_compl : a.exterior\a.boundary = (a.f '' closedBall 0 1)ᶜ := by
 ext x; constructor; rintro ⟨m, n⟩ ⟨y, h, rfl⟩
 rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp h) with i|j
 · exact (a.mem_exterior.mp m).not_gt i
 exact n (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr j))
 intro v
 exact ⟨fun k => v (image_mono ball_subset_closedBall k), fun k => v
     (image_mono sphere_subset_closedBall k)⟩

theorem isOpenEmbedding_interior :
    IsOpenEmbedding (Subtype.val ∘ Subtype.val : (a.collar.boundaryᶜ : Set a.exterior) → X) := by
 rw [a.collar_boundary]; refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
 rw [show range _ = a.exterior\a.boundary from by
      ext x; constructor; rintro ⟨w, rfl⟩; exact ⟨w.val.prop, w.prop⟩
      rintro ⟨i, j⟩; exact ⟨(⟨⟨x, i⟩, j⟩ : (((Subtype.val : a.exterior → X) ⁻¹' a.boundary)ᶜ : Set a.exterior)), rfl⟩]
 rw [a.interior_eq_compl]
 exact a.isClosed_closedBallImage.isOpen_compl

end
end EuclideanChart

end OAI.Topology.Schoenflies.Double
