module

public import OAI.Yamabe.Continuation.RelativePeriodicity
public import OAI.Yamabe.Continuation.LocalSplitting
public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

namespace OAI

/-!
For a homomorphism of topological groups with local sections,
apply the blocks lemma by identifying preimages of contractible
windows with a product with the kernel. Path-connectedness of the
kernel ensures changes of trivialization have no effect on cohomology.
-/

set_option autoImplicit false

noncomputable section
namespace Yamabe.Continuation.RationalCohomology.Hirsch

open Yamabe.Cohomology.AlexanderSpanier TopologicalSpace Topology Function

variable {E G : Type} [TopologicalSpace E] [Group E]
    [TopologicalSpace G] [Group G]
    (p : E →ₜ* G)

abbrev q : C(E,G) := ⟨p,p.continuous⟩

structure LocalSection (U : Opens (DiscreteCopy G)) where
  small : ContractibleSpace (baseSet U)
  s : C(baseSet U,E)
  right : ∀ x, p (s x) = x.val

private def box (S : Set G) : Opens (DiscreteCopy G) := ⟨DiscreteCopy.val ⁻¹' S,isOpen_discrete _⟩

private def inner (U : Opens (DiscreteCopy G)) : Opens G :=
  ⟨interior (baseSet U),isOpen_interior⟩

def cover [StronglyLocallyContractibleSpace G] (hp : HasLocalSections p) :
    Presheaf.LocalBasis (coarse G) where
  basis := {U | (∃ x, x ∈ inner U) ∧ Nonempty (LocalSection p U)}
  baseOpen W := inner W.val
  ne W := W.property.1
  sub W := fun _ hx => interior_subset (s := baseSet W.val) hx
  smaller x U hx := by
    obtain ⟨S,hS,hxS,s,hs⟩ := hp x
    obtain ⟨V,⟨hv,hc⟩,e⟩ := (contractible_basis x).mem_iff.mp
      (Filter.inter_mem (U.isOpen.mem_nhds hx) (hS.mem_nhds hxS))
    have hi : x ∈ inner (box V) := mem_interior_iff_mem_nhds.mpr hv
    let i : C(baseSet (box V),S) :=
      ⟨fun y => ⟨y,(e y.property).2⟩, continuous_subtype_val.subtype_mk _⟩
    let L : LocalSection p (box V) := ⟨hc,s.comp i,fun y => hs (i y)⟩
    exact ⟨⟨box V,⟨x,hi⟩,⟨L⟩⟩,hi,
      fun _ h => (e (interior_subset (s := V) h)).1,
      fun _ h => (e h).1⟩

namespace LocalSection

variable [IsTopologicalGroup E] {p} {U V : Opens (DiscreteCopy G)}

def delta (L : LocalSection p U) {Y : Type} [TopologicalSpace Y]
    (f : C(Y,baseSet U)) (g : C(Y,E)) (h : ∀ y, p (g y) = (f y).val) :
    C(Y,p.ker) where
  toFun y := ⟨(L.s (f y))⁻¹ * g y, by
    change p _ = 1
    rw [map_mul,map_inv,L.right,h,inv_mul_cancel]⟩
  continuous_toFun := by
    exact (((L.s.comp f).continuous.inv).mul g.continuous).subtype_mk _

def coord (L : LocalSection p U) : C(piece (q p) U,p.ker) :=
  L.delta (restrict (q p) U) ⟨_,continuous_subtype_val⟩ (fun _ => rfl)

def trivialize (L : LocalSection p U) : C(baseSet U × p.ker,piece (q p) U) where
  toFun z := ⟨L.s z.1 * z.2.val, by
    have hk : p z.2.val = 1 := z.2.property
    change p _ ∈ baseSet U
    rw [map_mul,L.right,hk,mul_one]
    exact z.1.property⟩
  continuous_toFun := by
    exact ((L.s.continuous.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem trivialize_coord (L : LocalSection p U) :
    L.trivialize.comp ((restrict (q p) U).prodMk L.coord) = .id _ :=
  ContinuousMap.ext fun _ => Subtype.ext (mul_inv_cancel_left ..)

theorem coord_trivialize (L : LocalSection p U) (x : baseSet U) (k : p.ker) :
    L.coord (L.trivialize (x,k)) = k := by
  apply Subtype.ext
  have hx : restrict (q p) U (L.trivialize (x,k)) = x := by
    apply Subtype.ext
    change p (L.s x * k.val) = x.val
    rw [map_mul,L.right,show p k.val = 1 from k.property,mul_one]
  change (L.s (restrict (q p) U (L.trivialize (x,k))))⁻¹ * (L.s x * k.val) = k.val
  rw [hx,inv_mul_cancel_left]

theorem bijective (L : LocalSection p U) : Bijective (H.pull L.coord) := by
  let := L.small
  obtain ⟨x,hx⟩ := id_nullhomotopic (baseSet U)
  let s : C(p.ker,piece (q p) U) := L.trivialize.comp (.prodMk (.const _ x) (.id _))
  apply pull_bijective _ s
  · have eq : L.coord.comp s = .id _ := ContinuousMap.ext (L.coord_trivialize x)
    rw [eq]
  · rw [← L.trivialize_coord]
    exact (ContinuousMap.Homotopic.refl L.trivialize).comp
      ((hx.symm.comp (.refl (restrict (q p) U))).prodMk (.refl L.coord))

/-- Window coordinate maps commute up to homotopy: the transition
factor comes from the (contractible) smaller window. -/
theorem natural [PathConnectedSpace p.ker]
    (L : LocalSection p U) (M : LocalSection p V) (e : V ≤ U) :
    (L.coord.comp (incl (q p) e)).Homotopic M.coord := by
  let t := L.delta (incl (.id G) e) M.s M.right
  let := M.small
  have ht : t.Homotopic (.const _ 1) := by
    obtain ⟨k,hk⟩ := (id_nullhomotopic (baseSet V)).comp_right t
    exact hk.trans (ContinuousMap.homotopic_const_iff.mpr (PathConnectedSpace.joined _ _))
  let r := restrict (q p) V
  let m : C(p.ker × p.ker,p.ker) :=
    ⟨fun z => z.1 * z.2,continuous_fst.mul continuous_snd⟩
  have eq1 : L.coord.comp (incl (q p) e) = m.comp ((t.comp r).prodMk M.coord) := by
    ext y
    let a := L.s (incl (.id G) e (r y))
    let b := M.s (r y)
    change a⁻¹ * y.val = a⁻¹ * b * (b⁻¹ * y.val)
    rw [mul_assoc,mul_inv_cancel_left]
  have eq2 : M.coord = m.comp (((ContinuousMap.const _ 1).comp r).prodMk M.coord) :=
    ContinuousMap.ext fun _ => (one_mul _).symm
  rw [eq2,eq1]
  exact .comp (.refl m) ((ht.comp (.refl r)).prodMk (.refl M.coord))

theorem comm [PathConnectedSpace p.ker]
    (L : LocalSection p U) (M : LocalSection p V) (e : V ≤ U) (a) :
    ((blocks (q p)).res e).onCohomology (H.pull L.coord a) = H.pull M.coord a :=
  (H.pull_comp L.coord (incl (q p) e) a).symm.trans (H.pull_homotopic (L.natural M e) _)

end LocalSection

variable [StronglyLocallyContractibleSpace G]
    [IsTopologicalGroup E] [MetrizableSpace E]
    [PathConnectedSpace p.ker]

theorem locallyStable_of_sections (hp : HasLocalSections p) : LocallyStable (q p) (cover p hp) := by
  let L (W : (cover p hp).Index) := Classical.choice W.property.2
  refine ⟨?_,fun W => (L W).small,
    blocks_flabb (q p),blocks_safe (q p),?_,?_⟩
  · intro x
    obtain ⟨U,_,hx,s,hs⟩ := hp x
    exact ⟨_,hs ⟨x,hx⟩⟩
  · intro W n a ha
    have iso := RationalComplex.Hom.iso_of_bijective (f := cochainComplex.pullbackHom (L W).coord) (L W).bijective
    obtain ⟨b,hb,rfl⟩ := iso.surj n _ ha
    exact ⟨⟨fun V => H.pull (L V).coord b,fun _ => hb.H_pull _,
      fun _ _ e => LocalSection.comm _ _ e b⟩,rfl⟩
  · intro U V e n a _ hz
    obtain ⟨b,rfl⟩ := (L U).bijective.2 a
    rw [(L U).comm (L V) e] at hz
    rw [(L V).bijective.1 (hz.trans (map_zero _).symm)]
    exact map_zero _

omit [MetrizableSpace E] [PathConnectedSpace p.ker] in
theorem kernel_of_windows (hp : HasLocalSections p) (d : ℤ)
    (h : ∀ W : (cover p hp).Index, VanishesAbove (piece (q p) W.val) d) :
    VanishesAbove p.ker d := by
  obtain ⟨W,_⟩ := (cover p hp).smaller 1 ⊤ trivial
  obtain ⟨L⟩ := W.property.2
  exact fun n hn a ha =>
    L.bijective.1 ((h W n hn _ (ha.H_pull L.coord)).trans (map_zero _).symm)

variable [MetrizableSpace G] [PreconnectedSpace G] [ContractibleSpace E]

public theorem bound_ker (hp : HasLocalSections p) (hx : VanishesAbove G 0) : VanishesAbove p.ker 0 :=
  kernel_of_windows p hp 0 ((locallyStable_of_sections p hp).bound_window hx)

public theorem poly_ker (hp : HasLocalSections p) (hx : PolynomialGenerator G) :
    VanishesAbove p.ker 1 :=
  kernel_of_windows p hp 1 ((locallyStable_of_sections p hp).poly_window hx)

end Yamabe.Continuation.RationalCohomology.Hirsch

end

end OAI
