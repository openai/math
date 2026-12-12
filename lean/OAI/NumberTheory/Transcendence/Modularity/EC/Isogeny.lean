module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Degree
public import OAI.NumberTheory.Transcendence.Modularity.EC.Infinitesimal
public import OAI.NumberTheory.Transcendence.Modularity.EC.IsoClassification
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import OAI.NumberTheory.Transcendence.Geo.Cycle.Family
import OAI.NumberTheory.Transcendence.Modularity.EC.FiberwiseFlat

/-!
# Nonzero maps are isogenies (local base)
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.Modularity.EC

variable {R S : Type} [CommRing R] [CommRing S]
variable {k : Type} [Field k]
variable (E F : EC k)

lemma height (x : E.scheme.X) : Order.height x + Order.coheight x = 1 := by
  rw [← E.scheme.π.rdim_eq,E.rdim,Nat.cast_one]

instance (x : E.scheme.X) : IsPrincipalIdealRing (E.scheme.X.Os x) := by
  have := E.scheme.π.isRegularLocalRing x
  apply Scheme.isPrincipalIdealRing_os_of_regular
  rw [← E.height x]; exact le_add_self


def generic := genericPoint E.scheme.X

open TopologicalSpace

lemma le_generic (x : E.scheme.X) : x ≤ E.generic :=
  Scheme.le_iff_specializes.mpr (genericPoint_specializes x)

lemma height_generic : Order.height E.generic = 1 := by
  have h := E.height E.generic
  rwa [Order.coheight_eq_zero.mpr (fun x _ => E.le_generic x),add_zero] at h

variable {E F}

private lemma asym {x y : E.scheme.X} (h : x ≤ y) (h' : y ≤ x) : x = y :=
  ((Scheme.le_iff_specializes.mp h').antisymm (Scheme.le_iff_specializes.mp h)).eq

lemma closed {x : E.scheme.X} (hx : x ≠ E.generic) : IsClosed ({x} : Set E.scheme.X) := by
  have hp : 1 ≤ Order.coheight x := Order.one_le_iff_ne_zero.mpr (fun h =>
    hx (asym (E.le_generic x) ((Order.coheight_eq_zero.mp h) (E.le_generic x))))
  have hz : Order.height x = 0 := by
    apply le_zero_iff.mp
    rw [← ENat.add_le_add_iff_right (k := 1) (by simp),zero_add]
    exact (add_le_add le_rfl hp).trans_eq (E.height x)
  apply isClosed_of_closure_subset
  intro y hy
  have hy' := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hy)
  exact asym hy' ((Order.height_eq_zero.mp hz) hy')


lemma finite_of_closed {U : Set E.scheme.X} (h : IsClosed U) (hn : E.generic ∉ U) :
    U.Finite := by
  obtain ⟨s,hs,hc,hi,rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible h
  apply hs.sUnion
  intro t ht
  let g := (hi _ ht).genericPoint
  have hg : IsGenericPoint g t := (hi _ ht).isGenericPoint_genericPoint (hc _ ht)
  have hne : g ≠ E.generic := fun e => hn ⟨t,ht,e ▸ hg.mem⟩
  exact (Set.finite_singleton g).subset (fun _ hy => (hg.specializes hy).mem_closed (closed hne) rfl)


lemma not_closed_generic : ¬ IsClosed ({E.generic} : Set E.scheme.X) := by
  intro h
  have hm : IsMin E.generic := by
    intro y hy
    obtain rfl : y = E.generic := (Scheme.le_iff_specializes.mp hy).mem_closed h rfl
    exact le_rfl
  exact zero_ne_one ((Order.height_eq_zero.mpr hm).symm.trans E.height_generic)

namespace Hom

lemma maps_generic {f : E.Hom F} (hf : f ≠ 0) :
    f.mor.hom E.generic = F.generic := by
  by_contra hne
  obtain ⟨A,i,_,y,hy⟩ := Scheme.exists_Spec_apply_eq (f.mor.hom E.generic)
  have hr : Set.range f.mor.hom ⊆ Set.range i := by
    rintro _ ⟨x,rfl⟩
    have hx := (Scheme.le_iff_specializes.mp (E.le_generic x)).map f.mor.hom.continuous
    have he := hx.mem_closed (closed hne) rfl
    exact ⟨y, hy.trans (Set.mem_singleton_iff.mp he).symm⟩
  obtain ⟨g,hg⟩ := constant_into_affine (IsOpenImmersion.lift _ _ hr)
  have eq := (IsOpenImmersion.lift_fac _ _ hr).symm.trans
    ((congrArg (· ≫ i) hg).trans (Category.assoc ..))

  apply hf
  apply Hom.ext
  intro B _ j P
  rw [zero_act, ← _root_.map_zero (f.act j)]
  apply F.lift_injective
  rw [lift_act, lift_act,eq]
  simp

instance {E F : EC R} (f : E.Hom F) : IsProper f.mor.hom :=
  have : IsProper (f.mor.hom ≫ F.scheme.π) := by rw [f.mor.over]; infer_instance
  IsProper.of_comp f.mor.hom F.scheme.π

lemma over_field {f : E.Hom F} (hf : f ≠ 0) :
    IsFinite f.mor.hom ∧ Flat f.mor.hom := by
  have : IsDominant f.mor.hom :=
    (isDominant_iff _).mpr (fun y =>
      (Scheme.le_iff_specializes.mp (F.le_generic y)).mem_closed isClosed_closure
        (subset_closure ⟨E.generic,maps_generic hf⟩))
  refine ⟨?_,Scheme.Hom.flat_of_pid _ (fun _ => inferInstance)⟩
  rw [IsFinite.iff_isProper_and_locallyQuasiFinite,
    locallyQuasiFinite_iff_finite_preimage_singleton]

  refine ⟨inferInstance,fun y => ?_⟩
  obtain rfl|hy := eq_or_ne y F.generic
  · refine (Set.finite_singleton E.generic).subset (fun x hx => ?_)
    have e : f.mor.hom x = F.generic := hx
    by_contra h
    have := f.mor.hom.isClosedMap _ (closed (show x ≠ E.generic from h))
    rw [Set.image_singleton, e] at this
    exact not_closed_generic this
  · apply finite_of_closed ((closed hy).preimage f.mor.hom.continuous)
    exact fun h => hy ((show f.mor.hom E.generic = y from h).symm.trans (maps_generic hf))

variable {E F : EC R} {f : E.Hom F}

instance (f : E.Hom F) : LocallyOfFinitePresentation f.mor.hom :=
  have : LocallyOfFinitePresentation (f.mor.hom ≫ F.scheme.π) := by rw [f.mor.over]; infer_instance
  locallyOfFinitePresentation_of_comp_ft f.mor.hom F.scheme.π

lemma finite_flat_all (h : ∀ {k : Type} [Field k] (i : R →+* k), f.map i ≠ 0) :
    IsFinite f.mor.hom ∧ Flat f.mor.hom := by
  have fi : IsFinite f.mor.hom :=
    Fiberwise.finite _ F.scheme.π (Fiberwise.fieldwise_of_model _ _ (fun v => by
      rw [← Sp.map_pre v]
      exact ⟨_,_,_,_,_,_,F.pullback _,f.pullback _,(over_field (h _)).1⟩))
  have : Flat (f.mor.hom ≫ F.scheme.π) := by rw [f.mor.over]; infer_instance

  exact ⟨fi,Fiberwise.flat _ F.scheme.π (Fiberwise.fieldwise_of_model _ _ (fun v => by
    rw [← Sp.map_pre v]
    exact ⟨_,_,_,_,_,_,F.pullback _,f.pullback _,(over_field (h _)).2⟩))⟩

lemma hasDegree_of_finite_flat [ConnectedSpace (Sp R)] [IsFinite f.mor.hom] [Flat f.mor.hom] :
    f.HasDegree f.degree := by
  have := GeometricallyConnected.connectedSpace E.scheme.π E.scheme.π.isOpenMap
  have := GeometricallyConnected.connectedSpace F.scheme.π F.scheme.π.isOpenMap
  let x : E.scheme.X := Classical.ofNonempty
  apply Classical.epsilon_spec (p := f.HasDegree)
  exact ⟨_, (hasDegree_of_ne_zero (Nat.ne_of_gt (Scheme.Hom.one_le_finrank_map f.mor.hom x))).mpr
    ⟨inferInstance,inferInstance,fun y =>
      f.mor.hom.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace ..⟩⟩

variable [IsLocalRing R]

lemma finite_flat (hf : f ≠ 0) : IsFinite f.mor.hom ∧ Flat f.mor.hom :=
  finite_flat_all (fun i => (f.map_eq_zero i).not.mpr hf)

lemma hasDegree_degree (f : E.Hom F) : f.HasDegree f.degree := by
  obtain rfl|hf := eq_or_ne f 0
  · rw [degree_zero]; exact zero_hasDegree
  obtain ⟨_,_⟩ := finite_flat hf
  have : PreconnectedSpace (PrimeSpectrum R) := by
    rw [preconnectedSpace_iff_clopen]
    intro s hs
    rcases s.eq_empty_or_nonempty with h|⟨x,hx⟩
    · exact .inl h
    · exact .inr (Set.eq_univ_of_forall fun y =>
        (IsLocalRing.specializes_closedPoint y).mem_open hs.isOpen
          ((IsLocalRing.specializes_closedPoint x).mem_closed hs.isClosed hx))
  have : ConnectedSpace (Sp R) := (⟨inferInstance⟩ : ConnectedSpace (PrimeSpectrum R))
  exact hasDegree_of_finite_flat


lemma degree_eq_zero : f.degree = 0 ↔ f = 0 := f.hasDegree_degree.eq_zero_iff

lemma degree_ne (hf : f ≠ 0) : f.degree ≠ 0 := degree_eq_zero.not.mpr hf

lemma degree_map (f : E.Hom F) (i : R →+* S) [Nontrivial S] :
    (f.map i).degree = f.degree := (f.hasDegree_degree.map i).degree

lemma of_degree_one (h : f.degree = 1) : ∃ σ : E.Iso F, σ.hom = f :=
  have := hasDegree_one.mp (h ▸ f.hasDegree_degree)
  f.of_mono

lemma surjective (hf : f ≠ 0) : Surjective f.mor.hom :=
  f.hasDegree_degree.surjective (degree_ne hf)

lemma pt_surjective [IsAlgClosed k] {E F : EC k} {f : E.Hom F} (hf : f ≠ 0) :
    Function.Surjective f.pt :=
  have := surjective hf
  f.act_surjective (RingHom.id _)

end Hom

lemma Iso.hasDegree {E F : EC R} (σ : E.Iso F) : σ.hom.HasDegree 1 :=
  Hom.hasDegree_one.mpr inferInstance

lemma Iso.degree [Nontrivial R] {E F : EC R} (σ : E.Iso F) : σ.hom.degree = 1 :=
  σ.hasDegree.degree

end OAI.NumberTheory.Transcendence.Modularity.EC
