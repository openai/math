import OAI.CategoryTheory.GroupoidCoefficients.CoordinateFunctions
import OAI.RepresentationTheory.Graded.Shapiro

/-!
A truncation by charge maps to its top cohomology layer.
-/

namespace OAI.RepresentationTheory.Graded.ChargeTruncation

noncomputable section

set_option genInjectivity false

open OAI.Algebra.BigradedComplex Algebraic
open scoped TensorProduct Classical

variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℂ U] [Module ℂ V] [Module ℂ W]
  {G : Type} [Group G] {S : DilationGroup G} {α : RationalRep S.O U}
  {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}
  {d e : ℤ} {i : Degree}

abbrev below (L : Grading ℂ U) (d : ℤ) : Submodule ℂ U :=
  region L (fun i => totalDegree i ≤ d)

theorem below_mono {L : Grading ℂ U} (h : d ≤ e) :
    below L d ≤ below L e :=
  fun _ hx => mem_region.mpr (fun i hi => le_trans (mem_region.mp hx i hi) h)

def truncation (C : Complex ℂ U) (d : ℤ) : Submodule ℂ U :=
  below C.toGrading d ⊓ (below C.toGrading d).comap C.d

theorem mono (C : Complex ℂ U) (h : d ≤ e) :
    truncation C d ≤ truncation C e :=
  fun _ hx => ⟨below_mono h hx.1, below_mono h hx.2⟩

theorem closed {x : U} (hx : x ∈ C.component i) (hi : totalDegree i ≤ d) (z : C.d x = 0) :
    x ∈ truncation C d :=
  ⟨region_on hx hi, Submodule.mem_comap.mpr (by rw [z]; exact Submodule.zero_mem _)⟩

theorem low {x : U} (hx : x ∈ C.component i) (hi : totalDegree i < d) :
    x ∈ truncation C d :=
  ⟨region_on hx hi.le,
    region_on (C.d_mem hx) (show totalDegree (i+step) ≤ d by rw [totalDegree_add, show totalDegree step = 1 from rfl]; omega)⟩

theorem cycle {x : U} (hx : x ∈ truncation C d) (g : x ∈ C.component i)
    (hi : totalDegree i = d) : C.d x = 0 := by
  by_contra h
  have v : totalDegree (i+step) ≤ d := region_witness (C.d_mem g) h hx.2
  rw [totalDegree_add, show totalDegree step = 1 from rfl] at v
  omega

theorem stable (C : Complex ℂ U) (d : ℤ) : Subcomplex C (truncation C d) where
  grade := by
    intro z x hx
    refine ⟨region_gr _ _ z hx.1, Submodule.mem_comap.mpr ?_⟩
    have b := region_gr _ _ z (show C.d x ∈ below C.toGrading d from hx.2)
    rw [scale_d] at b
    exact (Submodule.smul_mem_iff _ z.1.ne_zero).mp b
  d x hx := ⟨hx.2, Submodule.mem_comap.mpr (by rw [C.d_sq]; exact Submodule.zero_mem _)⟩

abbrev cx (C : Complex ℂ U) (d : ℤ) : Complex ℂ (truncation C d) :=
  (stable C d).sub

theorem into (C : Complex ℂ U) (d : ℤ) : ChainCompatible (cx C d) C (truncation C d).subtype :=
  (stable C d).into

theorem within (C : Complex ℂ U) (d : ℤ) :
    SupportedIn (cx C d).toGrading (fun i => totalDegree i ≤ d) :=
  fun _ x hx nz => region_witness ((into C d).grade hx) (fun e => nz (Subtype.ext e)) x.property.1

open OAI.CategoryTheory.GroupoidCoefficients (diagonal diagonal_region_stable)

theorem actStable (h : S.CompatibleAction C α) (d : ℤ) : α.Stable (truncation C d) :=
  fun g _ hx => ⟨diagonal_region_stable h.compat (· ≤ d) g hx.1,
    Submodule.mem_comap.mpr ((h.d g _).symm ▸ diagonal_region_stable h.compat (· ≤ d) g hx.2)⟩

def act (h : S.CompatibleAction C α) (d : ℤ) : RationalRep S.O (truncation C d) :=
  α.sub _ (actStable h d)

theorem maps (h : S.CompatibleAction C α) (d : ℤ) :
    (act h d).Intertwines α (truncation C d).subtype :=
  α.maps_sub _ (actStable h d)

theorem compatibleAction (h : S.CompatibleAction C α) (d : ℤ) :
    S.CompatibleAction (cx C d) (act h d) :=
  ⟨h.compat.reflect (into C d).grade (maps h d) (truncation C d).subtype_injective,
    fun g x => Subtype.ext (h.d g x.val)⟩

/-! ## Inclusions and natural maps -/

abbrev up (C : Complex ℂ U) (h : d ≤ e) : truncation C d →ₗ[ℂ] truncation C e :=
  Submodule.inclusion (mono C h)

theorem up_injective (C : Complex ℂ U) (h : d ≤ e) : Function.Injective (up C h) :=
  Submodule.inclusion_injective _

theorem up_chainCompatible (C : Complex ℂ U) (h : d ≤ e) :
    ChainCompatible (cx C d) (cx C e) (up C h) :=
  (into C e).cancel_left (truncation C e).subtype_injective (into C d)

theorem up_maps (h : S.CompatibleAction C α) (l : d ≤ e) :
    (act h d).Intertwines (act h e) (up C l) :=
  fun _ _ => rfl

theorem map_mem {f : U →ₗ[ℂ] V} (h : ChainCompatible C D f) {x : U}
    (hx : x ∈ truncation C d) : f x ∈ truncation D d :=
  ⟨region_map h.grade hx.1,
    Submodule.mem_comap.mpr ((h.d x) ▸ region_map h.grade hx.2)⟩

def liftMap {f : U →ₗ[ℂ] V} (h : ChainCompatible C D f) (d : ℤ) :
    truncation C d →ₗ[ℂ] truncation D d :=
  f.restrict (fun _ => map_mem h)

theorem liftMap_chainCompatible {f : U →ₗ[ℂ] V} (h : ChainCompatible C D f) (d : ℤ) :
    ChainCompatible (cx C d) (cx D d) (liftMap h d) :=
  (into D d).cancel_left (truncation D d).subtype_injective (h.comp (into C d))

/-! ## Cohomology -/

theorem co_within (C : Complex ℂ U) (d : ℤ) :
    SupportedIn (cohomologyGrading (cx C d)) (fun i => totalDegree i ≤ d) := by
  intro i v hv ne
  obtain ⟨x, g, z, rfl⟩ := rep_degree hv
  apply within C d g
  rintro rfl
  exact ne (classOf_zero _)

theorem co_injective (C : Complex ℂ U) (d : ℤ) :
    Function.Injective (into C d).co := by
  apply (into C d).graded_co.injective
  intro i v hv q
  by_contra ne
  have hi := co_within C d hv ne
  obtain ⟨x, g, z, rfl⟩ := rep_degree hv
  obtain ⟨y, dy⟩ := (classOf_eq_zero _).mp ((ChainCompatible.co_classOf _ z).symm.trans q)
  apply ne
  have hδ : totalDegree (i-step) < d := by
    have : totalDegree (i-step) + 1 = totalDegree i := by
      change _ + totalDegree step = _
      rw [← totalDegree_add, sub_add_cancel]
    omega
  refine (classOf_eq_zero z).mpr ⟨⟨C.proj (i-step) y, low ⟨y, rfl⟩ hδ⟩, Subtype.ext ?_⟩
  change C.d (C.proj _ y) = x.val
  rw [d_proj, sub_add_cancel, dy]
  exact C.mem_component.mp ((into C d).grade g)

theorem stableCycles (C : Complex ℂ U) : Subcomplex C C.d.ker where
  grade := by
    intro g x hx
    have e := scale_d C g x
    rw [LinearMap.mem_ker] at hx
    rw [hx, map_zero] at e
    exact LinearMap.mem_ker.mpr ((smul_eq_zero.mp e.symm).resolve_left g.1.ne_zero)
  d x _ := C.d_sq x

theorem cycleQuotient_chainCompatible (C : Complex ℂ U) :
    ChainCompatible (stableCycles C).sub (cohomologyComplex C) (cycleQuotient C) where
  grade _ x hx := classOf_degree x.property ((stableCycles C).into.grade hx)
  d x := by
    have e : (stableCycles C).sub.d x = 0 := Subtype.ext x.property
    rw [e, map_zero]; rfl

private def inducedAction (h : S.CompatibleAction C α) (g : G) : Cohomology C →ₗ[ℂ] Cohomology C :=
  descendCohomology (extendClass C ∘ₗ α g) (fun x => by
    rw [LinearMap.comp_apply, ← h.d g x, extendClass_eq (C.d_sq _)]
    exact (classOf_eq_zero _).mpr ⟨_, rfl⟩)

private theorem inducedAction_classOf (h : S.CompatibleAction C α) (g : G) (x : U) (z : C.d x = 0) :
    inducedAction h g (classOf C x z) = classOf C (α g x) (by rw [h.d g x, z, map_zero]) := by
  rw [inducedAction, descendCohomology_classOf, LinearMap.comp_apply]
  exact extendClass_eq _

def coAct (h : S.CompatibleAction C α) : RationalRep S.O (Cohomology C) :=
  (α.sub _ h.d.ker).desc (cycleQuotient C) (cycleQuotient_surj C) (inducedAction h)
    (fun g x => (inducedAction_classOf h g x.val x.property).symm)

theorem coAct_classOf (h : S.CompatibleAction C α) (g : G) (x : U) (z : C.d x = 0) :
    coAct h g (classOf C x z) = classOf C (α g x) (by rw [h.d g x, z, map_zero]) :=
  inducedAction_classOf h g x z

theorem coCompatibleAction (h : S.CompatibleAction C α) :
    S.CompatibleAction (cohomologyComplex C) (coAct h) := by
  have hs : S.CompatibleAction (stableCycles C).sub (α.sub _ h.d.ker) :=
    ⟨h.compat.reflect (stableCycles C).into.grade (α.maps_sub _ h.d.ker)
      C.d.ker.subtype_injective, fun g x => Subtype.ext (h.d g x.val)⟩
  exact hs.image (fun g x => (coAct_classOf h g x.val x.property).symm)
    (cycleQuotient_chainCompatible C) (cycleQuotient_surj C)

abbrev cohomologyLayer (C : Complex ℂ U) (d : ℤ) : Submodule ℂ (Cohomology C) :=
  diagonal (cohomologyGrading C) d

theorem cohomologyLayerStable (C : Complex ℂ U) (d : ℤ) :
    Subcomplex (cohomologyComplex C) (cohomologyLayer C d) :=
  ⟨region_gr _ _, fun _ _ => Submodule.zero_mem _⟩

abbrev cohomologyLayerCx (C : Complex ℂ U) (d : ℤ) : Complex ℂ (cohomologyLayer C d) :=
  (cohomologyLayerStable C d).sub

theorem cohomologyLayer_into (C : Complex ℂ U) (d : ℤ) :
    ChainCompatible (cohomologyLayerCx C d) (cohomologyComplex C) (cohomologyLayer C d).subtype :=
  (cohomologyLayerStable C d).into

theorem cohomologyLayer_within (C : Complex ℂ U) (d : ℤ) :
    SupportedIn (cohomologyLayerCx C d).toGrading (fun i => totalDegree i = d) :=
  fun _ x hx ne => region_witness ((cohomologyLayer_into C d).grade hx)
    (fun e => ne (Subtype.ext e)) x.property

def cohomologyLayerAct (h : S.CompatibleAction C α) (d : ℤ) :
    RationalRep S.O (cohomologyLayer C d) :=
  (coAct h).sub _ (OAI.CategoryTheory.GroupoidCoefficients.diagonal_stable (coCompatibleAction h).compat d)

theorem cohomologyLayer_maps (h : S.CompatibleAction C α) (d : ℤ) :
    (cohomologyLayerAct h d).Intertwines (coAct h) (cohomologyLayer C d).subtype :=
  (coAct h).maps_sub _ _

theorem cohomologyLayerCompatibleAction (h : S.CompatibleAction C α) (d : ℤ) :
    S.CompatibleAction (cohomologyLayerCx C d) (cohomologyLayerAct h d) :=
  ⟨(coCompatibleAction h).compat.reflect (cohomologyLayer_into C d).grade (cohomologyLayer_maps h d)
    (cohomologyLayer C d).subtype_injective,
    fun g x => Subtype.ext ((coCompatibleAction h).d g x.val)⟩

section
variable {L : Grading ℂ U}

def slice (L : Grading ℂ U) (d : ℤ) : U →ₗ[ℂ] U :=
  L.sumMaps fun i => if totalDegree i = d then LinearMap.id else 0

theorem slice_grade {x : U} (hx : x ∈ L.component i) (d : ℤ) :
    slice L d x = if totalDegree i = d then x else 0 := by
  rw [slice, L.sumMaps_apply hx]
  split <;> rfl

theorem slice_here {x : U} (hx : x ∈ diagonal L d) :
    slice L d x = x := by
  refine on_region hx (map_zero _) (fun _ _ a b => by rw [map_add, a, b]) ?_
  exact fun _ hi _ h => (slice_grade h d).trans (ite_eq_left hi)

theorem slice_missing {x : U} (hx : x ∈ region L (fun i => totalDegree i ≠ d)) :
    slice L d x = 0 := by
  refine on_region hx (map_zero _) (fun _ _ a b => by rw [map_add, a, b, add_zero]) ?_
  exact fun _ hi _ h => (slice_grade h d).trans (ite_eq_right hi)

theorem slice_act (h : S.Compat L α) (d : ℤ) (g : G) (x : U) :
    slice L d (α g x) = α g (slice L d x) := by
  induction x using L.induction with
  | H i x hx =>
    rw [slice_grade hx]
    split
    next hi => exact slice_here (OAI.CategoryTheory.GroupoidCoefficients.diagonal_stable h d g (region_on hx hi))
    next hi => rw [map_zero]
               exact slice_missing (diagonal_region_stable h (· ≠ d) g (region_on hx hi))
  | A => simp only [map_add, *]

end

private def topSlice (C : Complex ℂ U) (d : ℤ) : truncation C d →ₗ[ℂ] C.d.ker :=
  (slice C.toGrading d ∘ₗ (truncation C d).subtype).codRestrict _ (by
    intro x
    induction x using (within C d).induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
    | term i _ x hx =>
      rw [LinearMap.comp_apply, slice_grade ((into C d).grade hx)]
      split
      next hi => exact cycle x.property ((into C d).grade hx) hi
      next => exact Submodule.zero_mem _)

def topClass (C : Complex ℂ U) (d : ℤ) : truncation C d →ₗ[ℂ] cohomologyLayer C d :=
  (cycleQuotient C ∘ₗ topSlice C d).codRestrict _ (by
    intro x
    induction x using (within C d).induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
    | term i _ x hx =>
      have g := (into C d).grade hx
      rw [LinearMap.comp_apply]
      have s : (topSlice C d x).val = if totalDegree i = d then x.val else 0 :=
        slice_grade g d
      split at s
      next hi => exact region_on (classOf_degree (topSlice C d x).property (s.symm ▸ g)) hi
      next =>
        rw [show topSlice C d x = 0 from Subtype.ext s, map_zero]
        exact Submodule.zero_mem _)

theorem topClass_here {x : truncation C d} (hx : x ∈ (cx C d).component i)
    (hi : totalDegree i = d) :
    (topClass C d x).val =
    classOf C x.val (cycle x.property ((into C d).grade hx) hi) :=
  classOf_congr (show (topSlice C d x).val = x.val from
    (slice_grade ((into C d).grade hx) d).trans (ite_eq_left hi))

theorem topClass_other {x : truncation C d} (hx : x ∈ (cx C d).component i)
    (hi : totalDegree i ≠ d) :
    topClass C d x = 0 := by
  apply Subtype.ext
  have z : topSlice C d x = 0 := Subtype.ext
    ((slice_grade ((into C d).grade hx) d).trans (ite_eq_right hi))
  change cycleQuotient C (topSlice C d x) = 0
  rw [z, map_zero]

theorem topClass_chainCompatible (C : Complex ℂ U) (d : ℤ) :
    ChainCompatible (cx C d) (cohomologyLayerCx C d) (topClass C d) where
  grade i x hx := by
    by_cases hi : totalDegree i = d
    · apply (cohomologyLayer_into C d).grade.reflect (cohomologyLayer C d).subtype_injective
      change (topClass C d x).val ∈ _
      rw [topClass_here hx hi]
      exact classOf_degree _ ((into C d).grade hx)
    rw [topClass_other hx hi]; exact Submodule.zero_mem _
  d x := by
    have z (v : cohomologyLayer C d) : (cohomologyLayerCx C d).d v = 0 := Subtype.ext rfl
    rw [z]
    induction x using (cx C d).toGrading.induction with
    | A => simp [*]
    | H i x hx =>
      by_cases hi : totalDegree (i+step) = d
      · apply Subtype.ext
        rw [topClass_here ((cx C d).d_mem hx) hi]
        exact (classOf_eq_zero _).mpr ⟨x.val, rfl⟩
      exact topClass_other ((cx C d).d_mem hx) hi

theorem topClass_maps (h : S.CompatibleAction C α) (d : ℤ) :
    (act h d).Intertwines (cohomologyLayerAct h d) (topClass C d) := by
  intro g x
  apply Subtype.ext
  change cycleQuotient C (topSlice C d _) =
    coAct h g (classOf C (topSlice C d x).val (topSlice C d x).property)
  erw [coAct_classOf, cycleQuotient_eq]
  exact classOf_congr (slice_act h.compat d g x.val)

theorem topClass_up (C : Complex ℂ U) (h : d < e) (x : truncation C d) :
    topClass C e (up C h.le x) = 0 := by
  induction x using (within C d).induction with
  | zero => simp
  | add => simp [*]
  | term i hi _ hx => exact topClass_other ((up_chainCompatible _ h.le).grade hx) (by omega)

/-- The head is surjective even restricted to cycles. -/
theorem topClass_lift (C : Complex ℂ U) (d : ℤ) (y : cohomologyLayer C d) :
    ∃ x, (cx C d).d x = 0 ∧ topClass C d x = y := by
  induction y using (cohomologyLayer_within C d).induction with
  | zero => exact ⟨0,map_zero _,map_zero _⟩
  | add _ _ a b =>
    obtain ⟨x, hx, rfl⟩ := a; obtain ⟨y, hy, rfl⟩ := b
    exact ⟨x+y, by rw [map_add, hx, hy, add_zero], map_add ..⟩
  | term i hi y hy =>
    obtain ⟨x, hx, z, e⟩ := rep_degree ((cohomologyLayer_into C d).grade hy)
    let v : truncation C d := ⟨x, closed hx hi.le z⟩
    have hv : v ∈ (cx C d).component i :=
      (into C d).grade.reflect (truncation C d).subtype_injective hx
    exact ⟨v, Subtype.ext z, Subtype.ext ((topClass_here hv hi).trans e)⟩

end

end OAI.RepresentationTheory.Graded.ChargeTruncation
