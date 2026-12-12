module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.RegularSmooth
import OAI.NumberTheory.Transcendence.Geo.Spectral.Basic

/-!
# Regularity and relative dimension of smooth schemes

For points over fields: smooth implies regular; converse over perfect fields.
Relative dimension equals dimension plus codimension.

Also:
* coordinate-vs-cotangent-space criterion;
* relative dimension formula over more general noetherian bases;
* irreducible components of smooth schemes are open.
-/

@[expose] public section

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {x : X} {ι : Type*}
variable {R : Type u} [CommRing R] {k : Type u} [Field k]

namespace Scheme

lemma height_maximalIdeal_os (x : X) :
    (maximalIdeal (X.Os x)).height = Order.coheight x := by
  rw [← WithBot.coe_eq_coe, maximalIdeal_height_eq_ringKrullDim]
  exact ringKrullDim_stalk_eq_coheight x

lemma coheight_of_regular (x : X) [IsRegularLocalRing (X.Os x)] :
    Order.coheight x = embeddingDim (X.Os x) := by
  rw [← height_maximalIdeal_os, (regular_iff _).mp ‹_›]

namespace Hom

section Relative
variable {f : X ⟶ Y}

lemma SmoothAt.regular (h : f.SmoothAt x) [IsRegularLocalRing (Y.Os (f x))] :
    IsRegularLocalRing (X.Os x) :=
  h.formal.regular h.fpAt.essFiniteType

lemma SmoothAt.relative_dimension (h : f.SmoothAt x) [IsNoetherianRing (Y.Os (f x))] :
    Order.coheight (f x) + f.rdim x = Order.coheight x + (f.mapRes x).trdegENat := by
  rw [← height_maximalIdeal_os, ← height_maximalIdeal_os]
  exact h.formal.relative_dimension h.fpAt.essFiniteType

lemma Coord.linearIndependent_jet (z : ι → maximalIdeal (X.Os x))
    (h : f.Coord x (fun i => (z i).val)) :
    LinearIndependent (ResidueField (X.Os x)) (fun i => jet _ (z i)) :=
  h.formal.linearIndependent_jet z

lemma Coord.card_le_coheight_of_regular [IsRegularLocalRing (X.Os x)]
    {z : ι → X.Os x} (h : f.Coord x z)
    (hz : ∀ i, z i ∈ maximalIdeal (X.Os x)) :
    Nat.card ι ≤ Order.coheight x := by
  have := h.finite
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, coheight_of_regular, Nat.cast_le]
  exact (h.linearIndependent_jet (fun i => ⟨_,hz i⟩)).fintype_card_le_finrank

lemma SmoothAt.of_le {y : X} (h : f.SmoothAt x) (hle : x ≤ y) : f.SmoothAt y :=
  (h.eventually.filter_mono (show y ⤳ x from hle)).self_of_nhds

lemma SmoothAt.rdim_of_le {y : X} (h : f.SmoothAt x) (hle : x ≤ y) :
    f.rdim y = f.rdim x :=
  (h.eventually_rdim.filter_mono (show y ⤳ x from hle)).self_of_nhds

end Relative

section Affine

variable {f : X ⟶ Sp R}

lemma smoothAt_affine_iff :
    f.SmoothAt x ↔ f.FPAt x ∧ (f.pt (X.ptOs x)).toRingHom.FormallySmooth := by
  rw [← coord_empty (z := Empty.elim), Sp.coord_iff, RingHom.formalCoord_empty]

lemma SmoothAt.formal_affine (h : f.SmoothAt x) :
    (f.pt (X.ptOs x)).toRingHom.FormallySmooth :=
  (smoothAt_affine_iff.mp h).2

set_option backward.isDefEq.respectTransparency false in
lemma FPAt.essFiniteType_affine (h : f.FPAt x) :
    (f.pt (X.ptOs x)).toRingHom.EssFiniteType := by
  rw [Sp.toRingHom_pt_ptOs]
  refine RingHom.EssFiniteType.comp ?_ h.essFiniteType
  let p : PrimeSpectrum R := f x
  let := p.isPrime
  let := ((Sp R).ptOs (f x)).toRingHom.toAlgebra
  have : IsLocalization p.asIdeal.primeCompl _ := Sp.isLocalization_ptOs (f x)
  exact Algebra.EssFiniteType.of_isLocalization _ p.asIdeal.primeCompl

lemma SmoothAt.rdim_affine (h : f.SmoothAt x) :
    (f.pt (X.ptOs x)).toRingHom.rdim = f.rdim x := by
  obtain ⟨z,hz⟩ := h.exists_chart
  rw [(Sp.chart_iff.mp hz).2.rdim_eq, Nat.card_fin]

lemma res_comp_affine (f : X ⟶ Sp R) (x : X) :
    (IsLocalRing.residue (X.Os x)).comp (f.pt (X.ptOs x)).toRingHom =
      (f.pt (X.ptRes x)).toRingHom := by
  rw [ptRes_def, pt.pt_map, Sp.toRingHom_map]
  rfl

lemma FPAt.essFiniteType_res (h : f.FPAt x) :
    (f.pt (X.ptRes x)).toRingHom.EssFiniteType := by
  rw [← res_comp_affine]
  exact h.essFiniteType_affine.comp
    (RingHom.FiniteType.of_surjective _ IsLocalRing.residue_surjective).essFiniteType

end Affine

section Field

variable {f : X ⟶ Sp k}

lemma SmoothAt.isRegularLocalRing (h : f.SmoothAt x) :
    IsRegularLocalRing (X.Os x) :=
  h.formal_affine.isRegularLocalRing h.fpAt.essFiniteType_affine

lemma SmoothAt.isDomain (h : f.SmoothAt x) :
    IsDomain (X.Os x) :=
  have := h.isRegularLocalRing
  IsRegularLocalRing.isDomain _

lemma fpAt_smoothAt_iff_regular [PerfectField k] (h : f.FPAt x) :
    f.SmoothAt x ↔ IsRegularLocalRing (X.Os x) :=
  ⟨SmoothAt.isRegularLocalRing, fun _ => smoothAt_affine_iff.mpr
    ⟨h,.of_regular h.essFiniteType_affine⟩⟩

lemma SmoothAt.coord_iff_jet [PerfectField k] (h : f.SmoothAt x)
    (z : ι → maximalIdeal (X.Os x)) :
    f.Coord x (fun i => (z i).val) ↔
      LinearIndependent (ResidueField (X.Os x)) (fun i => jet _ (z i)) := by
  have := h.isRegularLocalRing
  rw [Sp.coord_iff, and_iff_right h.fpAt, RingHom.formalCoord_iff_jet h.formal_affine
      h.fpAt.essFiniteType_affine]
  rw [res_comp_affine]
  exact .of_perfectField h.fpAt.essFiniteType_res

lemma SmoothAt.rdim_eq_resTrdeg_add_coheight (h : f.SmoothAt x) :
    (f.rdim x : ℕ∞) = f.resTrdeg x + Order.coheight x := by
  have h' := h.formal_affine.dimension_eq h.fpAt.essFiniteType_affine
  rwa [h.rdim_affine, height_maximalIdeal_os, res_comp_affine] at h'

variable [LocallyOfFiniteType f]

lemma smoothAt_iff_regular [PerfectField k] :
    f.SmoothAt x ↔ IsRegularLocalRing (X.Os x) :=
  fpAt_smoothAt_iff_regular (f.fpAt x)

lemma SmoothAt.rdim_eq (h : f.SmoothAt x) :
    (f.rdim x : ℕ∞) = Order.height x + Order.coheight x := by
  rw [f.height_eq_resTrdeg]
  exact h.rdim_eq_resTrdeg_add_coheight

lemma Coord.height_add_card_le {z : ι → X.Os x} (h : f.Coord x z)
    (hz : ∀ i, z i ∈ maximalIdeal (X.Os x)) :
    Order.height x + Nat.card ι ≤ f.rdim x := by
  have := h.smoothAt.isRegularLocalRing
  rw [h.smoothAt.rdim_eq]
  exact add_le_add le_rfl (h.card_le_coheight_of_regular hz)

lemma SmoothAt.height_le (h : f.SmoothAt x) :
    Order.height x ≤ f.rdim x := by
  rw [h.rdim_eq]
  exact le_self_add

lemma SmoothAt.rdim_le (h : f.SmoothAt x) :
    (f.rdim x : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  obtain ⟨y,_,_,e⟩ := f.exists_height_eq_height_add_coheight x
  rw [← WithBot.coe_natCast, h.rdim_eq, ← e]
  exact height_le_dim y

lemma SmoothAt.rdim_eq_of_isMax (h : f.SmoothAt x) (hx : IsMax x) :
    (f.rdim x : ℕ∞) = Order.height x := by
  rw [h.rdim_eq, Order.coheight_eq_zero.mpr hx, add_zero]

lemma SmoothAt.rdim_eq_of_irreducible [IrreducibleSpace X] (h : f.SmoothAt x) :
    (f.rdim x : WithBot ℕ∞) = topologicalKrullDim X := by
  rw [← WithBot.coe_natCast,h.rdim_eq]
  exact f.height_add_coheight_of_irreducible x

end Field

lemma rdim_eq (f : X ⟶ Sp k) [Smooth f] (x : X) :
    (f.rdim x : ℕ∞) = Order.height x + Order.coheight x :=
  (f.smoothAt x).rdim_eq

lemma dim_eq_iSup_rdim (f : X ⟶ Sp k) [Smooth f] :
    topologicalKrullDim X = ⨆ x, (f.rdim x : WithBot ℕ∞) := by
  refine le_antisymm ?_ (iSup_le fun x => (f.smoothAt x).rdim_le)
  rw [topologicalKrullDim_eq, Order.krullDim_eq_iSup_height]
  refine iSup_le fun x => le_iSup_of_le x ?_
  rw [← WithBot.coe_natCast, WithBot.coe_le_coe]
  exact (f.smoothAt x).height_le

lemma smoothOfRelativeDimension_iff_max {f : X ⟶ Sp k} {n : ℕ} :
    SmoothOfRelativeDimension n f ↔ Smooth f ∧ ∀ x : X, IsMax x → Order.height x = n := by
  rw [smoothOfRelativeDimension_iff_rdim]
  constructor
  · exact fun ⟨h,e⟩ => ⟨h,fun x hx => by rw [← (f.smoothAt x).rdim_eq_of_isMax hx,e]⟩
  · rintro ⟨h,e⟩
    refine ⟨h,fun x => ?_⟩
    obtain ⟨y,_,hy,he⟩ := f.exists_height_eq_height_add_coheight x
    exact Nat.cast_inj (R := ℕ∞) |>.mp (by rw [f.rdim_eq, ← he, e y hy])

end Hom

lemma isField_os_of_isMax (hx : IsMax x) [_root_.IsReduced (X.Os x)] :
    IsField (X.Os x) :=
  have : Ring.KrullDimLE 0 (X.Os x) :=
    krullDimLE_of_coheight_le (by rw [Order.coheight_eq_zero.mpr hx]; exact bot_le)
  Ring.KrullDimLE.isField_of_isReduced

namespace Hom

variable (f : X ⟶ Sp k) [LocallyOfFiniteType f] [PerfectField k]

lemma smoothAt_iff_isReduced_of_isMax (hx : IsMax x) :
    f.SmoothAt x ↔ _root_.IsReduced (X.Os x) := by
  refine ⟨fun h => ?_, fun _ => smoothAt_iff_regular.mpr ?_⟩
  · have := h.isDomain
    infer_instance
  · let : Field (X.Os x) := (isField_os_of_isMax hx).toField
    exact inferInstanceAs (IsRegularLocalRing (X.Os x))

lemma smoothAt_of_isMax [IsReduced X] (hx : IsMax x) :
    f.SmoothAt x :=
  (f.smoothAt_iff_isReduced_of_isMax hx).mpr (isReduced_stalk_of_isReduced ..)

end Hom

section Components

open TopologicalSpace Topology

/-- Domain stalk gives a unique largest generization. -/
lemma exists_top_ge (x : X) [IsDomain (X.Os x)] :
    ∃ η : X, x ≤ η ∧ ∀ y, x ≤ y → y ≤ η := by
  let i : Sp (X.Os x) ⟶ X := (X.ptOs x).hom
  have hr (y : X) : y ∈ Set.range i ↔ x ≤ y := Set.ext_iff.mp range_fromSpecStalk y
  refine ⟨i ⊤,(hr _).mp (Set.mem_range_self _),fun y hy => ?_⟩
  obtain ⟨z,rfl⟩ := (hr y).mpr hy
  exact (show (⊤ : Sp _) ⤳ z from (show z ≤ ⊤ from le_top)).map i.continuous

lemma le_max_of_ge [IsDomain (X.Os x)]
    {y η : X} (hy : x ≤ y) (hη : x ≤ η) (hm : IsMax η) : y ≤ η := by
  obtain ⟨_,_,htop⟩ := exists_top_ge x
  exact (htop y hy).trans (hm (htop η hη))

lemma isMax_iff_generic : IsMax x ↔ x ∈ genericPoints X := by
  refine ⟨fun hm => ⟨isIrreducible_singleton.closure, ?_⟩, fun h y hy =>
    specializes_iff_closure_subset.mpr (h.2 isIrreducible_singleton.closure
      (specializes_iff_closure_subset.mp hy))⟩
  intro s hs hx
  have he : closure {hs.genericPoint} = closure s := hs.isGenericPoint_genericPoint_closure
  have hle : x ≤ hs.genericPoint :=
    specializes_iff_closure_subset.mpr (hx.trans (subset_closure.trans he.ge))
  exact subset_closure.trans (he.ge.trans (specializes_iff_closure_subset.mp (hm hle)))

lemma component_iff {s : Set X} :
    s ∈ irreducibleComponents X ↔ ∃ η, IsMax η ∧ closure {η} = s := by
  constructor
  · intro h
    have e := h.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ h)
    exact ⟨_,isMax_iff_generic.mpr (show closure _ ∈ _ from e ▸ h),e⟩
  · rintro ⟨η,hη,rfl⟩; exact isMax_iff_generic.mp hη

open OAI.NumberTheory.Transcendence.Spectral in
lemma mem_closure_open_iff [IsLocallyNoetherian X] {s : Set X} (hs : IsOpen s) :
    x ∈ closure s ↔ ∃ y ∈ s, x ≤ y := by
  refine ⟨?_,fun ⟨y,hy,hxy⟩ => (show y ⤳ x from hxy).mem_closed isClosed_closure
    (subset_closure hy)⟩
  intro hx
  obtain ⟨i,a,rfl⟩ := X.affineCover.exists_eq x
  let f := X.affineCover.f i
  have : IsNoetherian (X.affineCover.X i) := {}
  have : SpectralSpace (X.affineCover.X i) := ⟨⟩
  have ha : a ∈ closure (f ⁻¹' s) := by
    rw [← f.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage f.continuous]
    exact hx
  obtain ⟨b,hb,h⟩ := (isPatchClosed_of_isOpen (hs.preimage f.continuous)
    (NoetherianSpace.isCompact _)).mem_closure_iff.mp ha
  exact ⟨_,hb,h.map f.continuous⟩

variable [IsLocallyNoetherian X]

lemma mem_interior_closed_iff {s : Set X} (hs : IsClosed s) :
    x ∈ interior s ↔ ∀ y, x ≤ y → y ∈ s := by
  rw [← Set.notMem_compl_iff, ← closure_compl, mem_closure_open_iff hs.isOpen_compl]
  simp only [Set.mem_compl_iff, not_exists]
  exact forall_congr' fun _ => by tauto

lemma mem_interior_component [IsDomain (X.Os x)] {s : Set X}
    (hs : s ∈ irreducibleComponents X) (hx : x ∈ s) :
    x ∈ interior s := by
  obtain ⟨η,hη,rfl⟩ := component_iff.mp hs
  exact (mem_interior_closed_iff isClosed_closure).mpr fun y hy =>
    specializes_iff_mem_closure.mp (le_max_of_ge hy (specializes_iff_mem_closure.mpr hx) hη)

lemma isClopen_component (h : ∀ x, IsDomain (X.Os x))
    {s : Set X} (hs : s ∈ irreducibleComponents X) : IsClopen s := by
  have ho : IsOpen s := isOpen_iff_mem_nhds.mpr fun _ hx =>
    mem_interior_iff_mem_nhds.mp (mem_interior_component hs hx)
  exact ⟨isClosed_of_mem_irreducibleComponents _ hs, ho⟩

lemma connectedComponent_eq (h : ∀ x, IsDomain (X.Os x))
    {s : Set X} (hs : s ∈ irreducibleComponents X) (hx : x ∈ s) :
    _root_.connectedComponent x = s :=
  ((isClopen_component h hs).connectedComponent_subset hx).antisymm
    (hs.1.2.isPreconnected.subset_connectedComponent hx)

lemma isIntegral_of_domain [ConnectedSpace X] (h : ∀ x, IsDomain (X.Os x)) :
    IsIntegral X := by
  have : IrreducibleSpace X := by
    let x : X := Classical.ofNonempty
    have he := (isClopen_component h (irreducibleComponent_mem_irreducibleComponents x)).eq_univ
      isIrreducible_irreducibleComponent.1
    apply (irreducibleSpace_def _).mpr
    show IsIrreducible Set.univ
    rw [← he]
    exact isIrreducible_irreducibleComponent
  have : IsReduced X := @isReduced_of_isReduced_stalk X fun x =>
    inferInstanceAs (_root_.IsReduced (X.Os x))
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end Components

namespace Hom
variable (f : X ⟶ Sp k) [Smooth f]
include f

lemma isRegularLocalRing (x : X) : IsRegularLocalRing (X.Os x) :=
  (f.smoothAt x).isRegularLocalRing

lemma isDomain_os (x : X) : IsDomain (X.Os x) :=
  (f.smoothAt x).isDomain

lemma isIntegral_of_smooth [ConnectedSpace X] : IsIntegral X :=
  have := LocallyOfFiniteType.isLocallyNoetherian f
  isIntegral_of_domain f.isDomain_os

lemma isClopen_component_of_smooth {s : Set X} (hs : s ∈ irreducibleComponents X) :
    IsClopen s :=
  have := LocallyOfFiniteType.isLocallyNoetherian f
  isClopen_component f.isDomain_os hs

lemma irreducible_connectedComponent_of_smooth (x : X) :
    IsIrreducible (_root_.connectedComponent x) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  rw [connectedComponent_eq f.isDomain_os
    (irreducibleComponent_mem_irreducibleComponents x) mem_irreducibleComponent]
  exact isIrreducible_irreducibleComponent

lemma rdim_eq_dim [PreconnectedSpace X] (x : X) :
    (f.rdim x : WithBot ℕ∞) = topologicalKrullDim X :=
  have : ConnectedSpace X := ⟨⟨x⟩⟩
  have := f.isIntegral_of_smooth
  (f.smoothAt x).rdim_eq_of_irreducible

end Hom
end Scheme
end AlgebraicGeometry
