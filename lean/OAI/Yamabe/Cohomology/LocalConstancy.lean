module

public import OAI.Yamabe.Cohomology.MappingCone
public import OAI.Yamabe.Cohomology.FlabbyDescent
public import Mathlib.Topology.Connected.Clopen

namespace OAI

/-!
Constancy of cohomology on windows. Eventually we detect quasi-isomorphisms
on global sections under constancy conditions. We work with sections not
only on actual opens, but also on a larger lattice of subsets (the opens of
a finer topology). This lets us use e.g. a neighbourhood basis of contractible
subspaces without assuming they are themselves open.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Yamabe.Cohomology.AlexanderSpanier.Presheaf
open TopologicalSpace

variable {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]

/-- A neighbourhood basis (allowing membership in a larger lattice of
opens); `shadow` can typically be taken as interior. -/
structure LocalBasis (p : C(T,X)) where
  basis : Set (Opens T)
  baseOpen : {U // U ∈ basis} → Opens X
  ne : ∀ U, ∃ x, x ∈ baseOpen U
  sub : ∀ U, Opens.comap p (baseOpen U) ≤ U.val
  smaller (x : X) (U : Opens X) (hx : x ∈ U) :
    ∃ V, x ∈ baseOpen V ∧ baseOpen V ≤ U ∧ V.val ≤ Opens.comap p U

variable {p : C(T,X)}

abbrev LocalBasis.Index (B : LocalBasis p) := {U // U ∈ B.basis}

/-- A compatible family of classes on windows. -/
structure CompatibleClasses (F : Presheaf T) (B : LocalBasis p) (n : ℤ) where
  val : ∀ U : B.Index, (F U.val).H
  homogeneous : ∀ U, (F U.val).ClassHasDegree n (val U)
  comm : ∀ U V (e : V.val ≤ U.val), (F.res e).onCohomology (val U) = val V

/-- Every class on a window extends to a compatible family. -/
def Spreads (F : Presheaf T) (B : LocalBasis p) : Prop :=
  ∀ (U : B.Index) (n : ℤ) (a), (F U.val).ClassHasDegree n a → ∃ s : F.CompatibleClasses B n, s.val U = a

/-- Classes restrict injectively along window inclusions. -/
def Separating (F : Presheaf T) (B : LocalBasis p) : Prop :=
  ∀ (U V : B.Index) (e : V.val ≤ U.val) (n : ℤ), (F.res e).InjectiveAt n

variable {B : LocalBasis p}

theorem LocalBasis.induction [PreconnectedSpace X] (P : B.Index → Prop)
    (h : ∀ U V, V.val ≤ U.val → (P U ↔ P V)) (U) (hU : P U) (V) : P V := by
  let s := {x | ∃ W, P W ∧ x ∈ B.baseOpen W}
  have local_iff (W : B.Index) (x) (hx : x ∈ B.baseOpen W) : x ∈ s ↔ P W := by
    constructor
    · rintro ⟨Z,hZ,hx'⟩
      obtain ⟨A,_,_,e⟩ := B.smaller x (B.baseOpen W ⊓ B.baseOpen Z) ⟨hx,hx'⟩
      exact (h W A (fun _ hy => B.sub W (e hy).1)).mpr
        ((h Z A (fun _ hy => B.sub Z (e hy).2)).mp hZ)
    · exact fun hw => ⟨W,hw,hx⟩
  have cl : IsClopen s := by
    have so : IsOpen s := by
      refine isOpen_iff_forall_mem_open.mpr ?_
      rintro x ⟨W,hW,hx⟩
      exact ⟨B.baseOpen W,fun _ hy => ⟨W,hW,hy⟩,(B.baseOpen W).isOpen,hx⟩
    have co : IsOpen sᶜ := by
      refine isOpen_iff_forall_mem_open.mpr (fun x hx => ?_)
      obtain ⟨A,hx',_⟩ := B.smaller x ⊤ trivial
      refine ⟨_,fun y hy hys => hx ((local_iff A _ hx').mpr ?_),(B.baseOpen A).isOpen,hx'⟩
      exact (local_iff A _ hy).mp hys
    exact ⟨isOpen_compl_iff.mp co,so⟩
  obtain ⟨x,hx⟩ := B.ne U
  obtain ⟨y,hy⟩ := B.ne V
  exact (local_iff V _ hy).mp (by rw [cl.eq_univ ⟨x,U,hU,hx⟩]; trivial)

variable {F : Presheaf T} {G : Presheaf T} {n : ℤ}

theorem Separating.zero [PreconnectedSpace X] (hf : F.Separating B)
    (s : F.CompatibleClasses B n) (U) (hs : s.val U = 0) (V) : s.val V = 0 := by
  refine LocalBasis.induction (fun W => s.val W = 0) ?_ U hs V
  intro W Z e
  rw [← s.comm W Z e]
  exact ⟨fun hw => by rw [hw,map_zero], hf W Z e n _ (s.homogeneous W)⟩

theorem Spreads.surj (hf : F.Spreads B)
    (U V : B.Index) (e : V.val ≤ U.val) (m : ℤ) : (F.res e).SurjectiveAt m := by
  intro a ha
  obtain ⟨s,rfl⟩ := hf V m a ha
  exact ⟨_,s.homogeneous U,s.comm U V e⟩

theorem spreads_of_top (h : ∀ U : B.Index, ∀ m, (F.res (le_top (a := U.val))).SurjectiveAt m) :
    F.Spreads B := by
  intro U m a ha
  obtain ⟨c,hc,rfl⟩ := h U m a ha
  exact ⟨⟨fun _ => (F.res le_top).onCohomology c,fun _ => (F.res _).maps_classHasDegree hc,
    fun _ _ e => F.trans_h _ e _⟩,rfl⟩

namespace Map
variable (f : F.Map G)

def sections (s : F.CompatibleClasses B n) : G.CompatibleClasses B n where
  val U := (f U.val).onCohomology (s.val U)
  homogeneous U := (f _).maps_classHasDegree (s.homogeneous U)
  comm U V e := by rw [f.comm_h,s.comm U V e]

def sendSections (m : ℤ) (s : G.CompatibleClasses B (m-1)) : f.cone.CompatibleClasses B m where
  val U := (f U.val).send (s.val U)
  homogeneous U := (f _).classHasDegree_send' (s.homogeneous U)
  comm U V e := by rw [f.res_send,s.comm U V e]

theorem cone_spreads (hg : G.Spreads B)
    (hi : ∀ U : B.Index, ∀ m, (f U.val).InjectiveAt m) : f.cone.Spreads B := by
  intro U m c hc
  have hz := hi U m _ ((f _).fst.maps_classHasDegree hc) ((f _).h_fst c)
  obtain ⟨b,hb,rfl⟩ := ((f _).atCone_classHasDegree hc).mp hz
  obtain ⟨s,rfl⟩ := hg U _ b hb
  exact ⟨f.sendSections _ s,rfl⟩

theorem cone_separating (hf : F.Spreads B) (hg : G.Separating B)
    (hf' : F.Separating B) : f.cone.Separating B := by
  intro U V e m c hc hzero
  have hz := hf' U V e m _ ((f _).fst.maps_classHasDegree hc) (by rw [f.res_fst,hzero,map_zero])
  obtain ⟨b,hb,rfl⟩ := ((f _).atCone_classHasDegree hc).mp hz
  rw [f.res_send] at hzero
  obtain ⟨a,ha,eq⟩ := ((f _).atY_classHasDegree ((G.res e).maps_classHasDegree hb)).mp hzero
  obtain ⟨a',ha',rfl⟩ := hf.surj U V e _ _ ha
  rw [← f.comm_h] at eq
  exact ((f _).atY _).mpr ⟨_,(hg U V e _).eq ((f _).maps_classHasDegree ha') hb eq⟩

/-- Under constancy conditions, any nonzero cone cohomology
on a window forces existence of a nonzero section. -/
theorem cone_localBasis_zero [PreconnectedSpace X] (hf : F.Spreads B)
    (hg : G.Spreads B) (sep : G.Separating B)
    (hz : ∀ s : f.cone.CompatibleClasses B n, ∀ U, s.val U = 0)
    (U : B.Index) : (f.cone U.val).Vanishes n := by
  -- cokernels spread, so they must vanish
  have surj (V : B.Index) : (f V.val).SurjectiveAt (n-1) := by
    intro b hb
    obtain ⟨s,rfl⟩ := hg V _ b hb
    exact ((f _).atY_classHasDegree hb).mp (hz (f.sendSections n s) V)
  refine (f U.val).cone_vanishes_iff.mpr ⟨?_,surj U⟩
  intro a ha h
  -- kernels spread too
  obtain ⟨s,rfl⟩ := hf U n a ha
  have hv (V : B.Index) : (f V.val).onCohomology (s.val V) = 0 :=
    sep.zero (f.sections s) U h V
  -- kernels are now isomorphic to cone cohomology
  choose c hc eq using fun V => ((f _).atX_classHasDegree (s.homogeneous V)).mp (hv V)
  have com (V W : B.Index) (e : W.val ≤ V.val) : (f.cone.res e).onCohomology (c V) = c W := by
    apply ((f _).fst_injective (surj W)).eq ((f.cone.res _).maps_classHasDegree (hc V)) (hc W)
    rw [← f.res_fst,eq,eq,s.comm V W e]
  have zero : c U = 0 := hz ⟨c,hc,com⟩ U
  rw [← eq,zero,map_zero]

end Map

/-- If the cohomology functor in degree n on actual opens has descent and
no global sections, and window restrictions are injective, then any
compatible family on windows must vanish. -/
theorem section_zero (hf : (F.push p).Flabby) (hz : (F.push p).Vanishes (n-1))
    (ht : (F ⊤).Vanishes n) (hsep : F.Separating B)
    (s : F.CompatibleClasses B n) (U : B.Index) : s.val U = 0 := by
  let a (V : B.Index) : (F.push p (B.baseOpen V)).H := (F.res (B.sub V)).onCohomology (s.val V)
  have ha (V) : (F.push p (B.baseOpen V)).ClassHasDegree n (a V) := (F.res _).maps_classHasDegree (s.homogeneous V)
  have com (V W : B.Index) (e : W.val ≤ V.val) (d : B.baseOpen W ≤ B.baseOpen V) :
      ((F.push p).res d).onCohomology (a V) = a W := by
    change (F.res (show Opens.comap p _ ≤ Opens.comap p _ from fun _ h => d h)).onCohomology
      ((F.res (B.sub V)).onCohomology (s.val V)) = (F.res (B.sub W)).onCohomology (s.val W)
    rw [← s.comm V W e,F.trans_h,F.trans_h]
  obtain ⟨b,hb,eq⟩ : ∃ b, (F.push p ⊤).ClassHasDegree n b ∧ ∀ V, ((F.push p).res le_top).onCohomology b = a V := by
    refine descent hf hz B.baseOpen ?_ _ a ha ?_
    · intro x hx
      obtain ⟨W,hw,_⟩ := B.smaller x ⊤ hx
      exact ⟨W,hw⟩
    · intro V W
      refine sep hf hz _ _ ((RationalComplex.Hom.maps_classHasDegree _ (ha V))) ((RationalComplex.Hom.maps_classHasDegree _ (ha W))) ?_
      intro x hx
      obtain ⟨Z,hx',d,e⟩ := B.smaller x _ hx
      refine ⟨B.baseOpen Z,hx',d,?_⟩
      rw [trans_h,trans_h,com V Z (fun _ h => B.sub V (e h).1),
        com W Z (fun _ h => B.sub W (e h).2)]
  have bz : b = 0 := ht b hb
  have az : a U = 0 := by rw [← eq,bz,map_zero]
  obtain ⟨x,hx⟩ := B.ne U
  obtain ⟨V,_,_,e⟩ := B.smaller x _ hx
  refine hsep U V (e.trans (B.sub U)) _ _ (s.homogeneous U) ?_
  change (F.res (B.sub U)).onCohomology _ = 0 at az
  rw [← F.trans_h (B.sub U) e,az,map_zero]

theorem z_of_localBasis (hf : (F.push p).Flabby) (hz : (F.push p).Vanishes (n-1))
    (hw : ∀ W : B.Index, (F W.val).Vanishes n) : (F.push p).Vanishes n := by
  intro U a ha
  refine eq_zero hf hz a ha (fun x hx => ?_)
  obtain ⟨W,hx',d,e⟩ := B.smaller x U hx
  refine ⟨B.baseOpen W,hx',d,?_⟩
  have h : (F.res e).onCohomology a = 0 := hw W _ ((F.res e).maps_classHasDegree ha)
  -- express restrict of a via intermediate W
  exact (F.trans_h e (B.sub W) a).symm.trans (by rw [h]; exact map_zero _)

/-- Hypotheses for global detection of window quasi-isomorphism. -/
structure LocalDescent (F : Presheaf T) (B : LocalBasis p) : Prop where
  flabby : (F.push p).Flabby
  bounded_below : (F.push p).BoundedBelow
  spreads : F.Spreads B
  separating : F.Separating B

theorem Map.cone_stable (f : F.Map G) (hf : F.LocalDescent B) (hg : G.LocalDescent B)
    (hi : ∀ U : B.Index, ∀ m, (f U.val).InjectiveAt m) : f.cone.LocalDescent B where
  flabby := (f.push p).cone_flabby hf.flabby hg.flabby
  bounded_below := (f.push p).cone_safe hf.bounded_below hg.bounded_below
  spreads := f.cone_spreads hg.spreads hi
  separating := f.cone_separating hf.spreads hg.separating hf.separating

/-- Detection of window quasi-isomorphism on global sections. -/
theorem Map.iso_localBasis [PreconnectedSpace X] (f : F.Map G)
    (hf : F.LocalDescent B) (hg : G.LocalDescent B) (ht : (f ⊤).QuasiIso) (U : B.Index) :
    (f U.val).QuasiIso := by
  have fl : (f.cone.push p).Flabby := (f.push p).cone_flabby hf.flabby hg.flabby
  have sf : (f.cone.push p).BoundedBelow := (f.push p).cone_safe hf.bounded_below hg.bounded_below
  have step (m) (hz : (f.cone.push p).Vanishes (m-1)) :
      ∀ W : B.Index, (f.cone W.val).Vanishes m :=
    f.cone_localBasis_zero hf.spreads hg.spreads hg.separating
      (section_zero fl hz ((f ⊤).iso_iff_cone.mp ht m)
        (f.cone_separating hf.spreads hg.separating hf.separating))
  obtain ⟨b,hb⟩ := sf
  have ind (k : ℕ) : ∀ m < b+k, (f.cone.push p).Vanishes m := by
    induction k with
    | zero => exact fun _ hm V => hb V _ (by simpa using hm)
    | succ k ih =>
      intro m hm
      have hz := ih (m-1) (by omega)
      exact z_of_localBasis fl hz (step m hz)
  exact (f U.val).iso_iff_cone.mpr (fun m =>
    step m (ind (m-b).toNat (m-1) (by omega)) U)

end Yamabe.Cohomology.AlexanderSpanier.Presheaf

end

end

end OAI
