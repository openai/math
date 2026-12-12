module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
public import Mathlib.RingTheory.Length
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.LocalRing.Length
import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Length formula for ranks of finite flat morphisms -/

public section

open CategoryTheory Limits
open scoped ENat

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} {K : Type u} [Field K]

variable (f : X ⟶ Sp K) [IsFinite f]

omit [IsFinite f] in
private lemma preimage_singleton (k : Sp K) :
    f ⁻¹' {k} = Set.univ := Set.eq_univ_of_forall fun _ => Subsingleton.elim ..

include f in
lemma finite_of_isFinite_field : Finite X := by
  let p : Sp K := IsLocalRing.closedPoint K
  exact Set.finite_univ_iff.mp (preimage_singleton f p ▸ f.finite_preimage_singleton p)

include f in
lemma discrete_of_isFinite_field : DiscreteTopology X := by
  let p : Sp K := IsLocalRing.closedPoint K
  exact isDiscrete_univ_iff.mp (preimage_singleton f p ▸ f.isDiscrete_preimage_singleton p)

open IsLocalRing in
private lemma length_of_retract {A : Type u} [CommRing A] [IsLocalRing A] [Algebra K A]
    (r : A →+* K) [IsLocalHom r] (e : Function.LeftInverse r (algebraMap K A)) :
    Module.length K A = Module.length A A := by
  rw [length_restrictScalars K A,
    Module.length_eq_of_surjective (R := ResidueField A) (S := ResidueField K)]
  · simp
  intro x
  let ρ := ResidueField.lift r
  refine ⟨IsLocalRing.residue K (ρ x), ρ.injective ?_⟩
  change r (algebraMap K A (ρ x)) = ρ x
  apply e

lemma finrank_field_of_rational [Fintype X] (k : Sp K)
    (h : ∀ x : X, ∃ a : X.pt K, a.support = x ∧ a.hom ≫ f = 𝟙 _) :
    (f.finrank k : ℕ∞) = ∑ x : X, Module.length (X.Os x) (X.Os x) := by
  have := f.discrete_of_isFinite_field
  have := isAffine_of_isAffineHom f
  let b : K →+* Γ(X, ⊤) := Sp.pre (X.isoSpec.inv ≫ f)
  let := b.toAlgebra
  let g (x : X) := X.germOs ⊤ x trivial
  let (x : X) := ((g x).comp b).toAlgebra
  have hb : Sp.map (algebraMap K Γ(X, ⊤)) = X.isoSpec.inv ≫ f := Sp.map_pre _
  have : Module.Finite K Γ(X, ⊤) := by
    rw [← RingHom.finite_algebraMap]
    apply (IsFinite.SpecMap_iff (CommRingCat.ofHom _)).mp
    change IsFinite (Sp.map (algebraMap K Γ(X, ⊤)))
    rw [hb]
    infer_instance
  rw [← finrank_comp_left_of_isIso X.isoSpec.inv, ← hb]
  change ((Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, ⊤)))).finrank
    (show PrimeSpectrum K from k) : ℕ∞) = _
  rw [Scheme.Hom.finrank_SpecMap_algebraMap K Γ(X, ⊤), Module.rankAtStalk_eq_finrank_of_free]
  let g' (x : X) : Γ(X, ⊤) →ₐ[K] X.Os x := ⟨g x, fun _ => rfl⟩
  let G := LinearMap.pi fun x : X => (g' x).toLinearMap
  have bij : Function.Bijective G := by
    constructor
    · intro s t e
      exact X.germOs_ext fun x _ => congrFun e x
    · intro s
      have hs : X.RegOn (⊤ : X.Opens) s := by
        intro x _
        obtain ⟨t,ht,e⟩ := X.exists_regAt (s x)
        apply ht.congr
        simpa [nhds_discrete, Filter.EventuallyEq] using e
      exact ⟨hs.sectionOf, funext fun x => hs.germOs_sectionOf x trivial⟩
  change (Module.finrank K Γ(X, ⊤) : ℕ∞) = _
  rw [← Module.length_eq_finrank, (LinearEquiv.ofBijective _ bij).length_eq,
    Module.length_pi_of_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨a, rfl, ea⟩ := h x
  apply length_of_retract a.evalOs
  suffices e : a.evalOs.comp (algebraMap K _) = RingHom.id K from RingHom.congr_fun e
  apply Function.LeftInverse.injective Sp.pre_map
  have e : Sp.map (g a.support) = (X.ptOs _).hom ≫ X.isoSpec.hom :=
    (X.fromSpecStalk_toSpecΓ _).symm
  rw [Sp.map_id, Sp.map_comp]
  change Sp.map _ ≫ Sp.map ((g _).comp (algebraMap K Γ(X, ⊤))) = _
  rw [Sp.map_comp, hb, e, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, ← Scheme.pt.hom_map, a.ptOs_map_evalOs, ea]

lemma finrank_field [Fintype X] [IsAlgClosed K] (k : Sp K) :
    (f.finrank k : ℕ∞) = ∑ x : X, Module.length (X.Os x) (X.Os x) := by
  have := f.discrete_of_isFinite_field
  exact f.finrank_field_of_rational k fun x =>
    ⟨⟨pointOfClosedPoint f x (isClosed_discrete _)⟩,
      pointOfClosedPoint_apply .., pointOfClosedPoint_comp ..⟩

open IsLocalRing in
lemma EtaleAt.map_maximalIdeal {g : X ⟶ Y} {x : X} (h : g.EtaleAt x) :
    (maximalIdeal _).map (g.mapOs x) = maximalIdeal _ := by
  let := (g.mapOs x).toAlgebra
  have : IsLocalHom (algebraMap (Y.Os (g x)) (X.Os x)) :=
    inferInstanceAs (IsLocalHom (g.mapOs x))
  have : Algebra.EssFiniteType (Y.Os (g x)) (X.Os x) := h.fpAt.essFiniteType
  have : Algebra.FormallyUnramified (Y.Os (g x)) (X.Os x) := h.formal.formallyUnramified
  exact Algebra.FormallyUnramified.map_maximalIdeal (R := Y.Os (g x)) (S := X.Os x)

lemma EtaleAt.length_os {g : X ⟶ Y} {x : X} (h : g.EtaleAt x) :
    Module.length (X.Os x) (X.Os x) = Module.length (Y.Os (g x)) (Y.Os (g x)) := by
  let := (g.mapOs x).toAlgebra
  have : IsLocalHom (algebraMap (Y.Os (g x)) (X.Os x)) :=
    inferInstanceAs (IsLocalHom (g.mapOs x))
  have : Module.Flat (Y.Os (g x)) (X.Os x) := h.smoothAt.flat
  rw [← (TensorProduct.AlgebraTensorModule.rid (Y.Os (g x)) _ _).length_eq,
      IsLocalRing.length_baseChange, RingHom.algebraMap_toAlgebra, h.map_maximalIdeal,
      (Module.length_eq_one_iff (R := X.Os x)).mpr _, mul_one]
  exact isSimpleModule_iff_isCoatom.mpr Ideal.IsMaximal.out

lemma length_os_sp (k : Sp K) :
    Module.length ((Sp K).Os k) ((Sp K).Os k) = 1 := by
  let := Fintype.ofFinite (Sp K)
  have h := finrank_field_of_rational (𝟙 (Sp K)) k (fun x =>
    ⟨⟨𝟙 _⟩, Subsingleton.elim .., Category.id_comp _⟩)
  rw [finrank_eq_one_of_isIso, Fintype.sum_eq_single k _] at h
  simpa using h.symm
  exact fun x hx => False.elim (hx (Subsingleton.elim ..))

variable [IsAlgClosed K]
variable (g : X ⟶ Y) [IsFinite g] (y : Y.pt K)

noncomputable def pointsFiberEquiv :
    {x : X.pt K // g.pt x = y} ≃ (pullback g y.hom : Scheme) := by
  let i := pullback.fst g y.hom
  let p := pullback.snd g y.hom
  let ℓ (x : {x : X.pt K // g.pt x = y}) : Sp K ⟶ pullback g y.hom :=
    pullback.lift x.val.hom (𝟙 _) (by rw [← Scheme.pt.hom_pt, x.property, Category.id_comp])
  refine Equiv.ofBijective (fun x => ℓ x (IsLocalRing.closedPoint K)) ?_
  constructor
  · intro x x' h
    have e := ext_of_apply_closedPoint_eq p (pullback.lift_snd ..) (pullback.lift_snd ..) h
    apply Subtype.ext ∘ Scheme.pt.ext
    exact (pullback.lift_fst ..).symm.trans
      ((e =≫ pullback.fst _ _).trans (pullback.lift_fst ..))
  · have := p.discrete_of_isFinite_field
    intro z
    let a := pointOfClosedPoint p z (isClosed_discrete _)
    have ea : a ≫ p = 𝟙 _ := pointOfClosedPoint_comp ..
    refine ⟨⟨⟨a ≫ i⟩, Scheme.pt.ext ?_⟩, ?_⟩
    · change (a ≫ pullback.fst ..) ≫ _ = _
      rw [Category.assoc, pullback.condition, ← Category.assoc, ea, Category.id_comp]
    · dsimp only
      rw [show ℓ _ = a from ?_]
      · exact pointOfClosedPoint_apply ..
      · exact pullback.hom_ext (pullback.lift_fst ..)
          ((pullback.lift_snd ..).trans ea.symm)

lemma pointsFiberEquiv_support (x : {x : X.pt K // g.pt x = y}) :
    (pullback.fst g y.hom : _ ⟶ X) (g.pointsFiberEquiv y x) = x.val.support := by
  let p : Sp K := IsLocalRing.closedPoint K
  let l : Sp K ⟶ pullback g y.hom :=
    pullback.lift x.val.hom (𝟙 _) (by rw [← Scheme.pt.hom_pt, x.property, Category.id_comp])
  change pullback.fst g y.hom (l p) = x.val.support
  exact (Scheme.Hom.comp_apply l (pullback.fst g y.hom) p).symm.trans
    (congrArg (fun f : Sp K ⟶ X => f p) (pullback.lift_fst ..))

lemma finite_pointsFiber : Finite {x : X.pt K // g.pt x = y} := by
  have := finite_of_isFinite_field (pullback.snd g y.hom)
  exact Finite.of_equiv _ (g.pointsFiberEquiv y).symm

lemma finrank_eq_card_pointsFiber [Flat g] (h : ∀ x : X.pt K, g.pt x = y → g.EtaleAt x.support) :
    g.finrank y.support = Nat.card {x : X.pt K // g.pt x = y} := by
  let p := pullback.snd g y.hom
  have := finite_of_isFinite_field p
  let := Fintype.ofFinite (pullback g y.hom : Scheme)
  rw [Nat.card_congr (g.pointsFiberEquiv y), Nat.card_eq_fintype_card]
  have et (z : (pullback g y.hom : Scheme)) : EtaleAt p z := by
    apply EtaleAt.baseChange (IsPullback.of_hasPullback g y.hom)
    obtain ⟨x,rfl⟩ := (g.pointsFiberEquiv y).surjective z
    rw [pointsFiberEquiv_support]
    exact h x.val x.property
  erw [Scheme.pt.support, ← finrank_pullback_snd, ← Nat.cast_inj (R := ℕ∞), finrank_field]
  simp_rw [fun z => (et z).length_os, length_os_sp]
  simp

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.SFT.Hom

variable {S : Scheme.{u}} {X Y : SFT S} {K : Type u} [Field K] {s : S.pt K}
variable (g : X ⟶ Y) (y : Y.pt s)

@[expose] def pointsFiberValEquiv : {x : X.pt s // g.pt x = y} ≃
    {x : X.X.pt K // g.hom.pt x = y.val} where
  toFun x := ⟨x.val.val, congrArg Subtype.val x.property⟩
  invFun x := ⟨⟨x.val, by rw [← pt_over, x.property]; exact y.property⟩, Subtype.ext x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [IsFinite g.hom] [IsAlgClosed K]

lemma finite_pointsFiber : Finite {x : X.pt s // g.pt x = y} := by
  have := g.hom.finite_pointsFiber y.val
  exact Finite.of_equiv _ (g.pointsFiberValEquiv y).symm

lemma finrank_eq_card_pointsFiber [Flat g.hom]
    (h : ∀ x : X.pt s, g.pt x = y → g.hom.EtaleAt x.val.support) :
    g.hom.finrank y.val.support = Nat.card {x : X.pt s // g.pt x = y} := by
  rw [Nat.card_congr (g.pointsFiberValEquiv y), Scheme.Hom.finrank_eq_card_pointsFiber]
  intro x hx
  let z := (g.pointsFiberValEquiv y).symm ⟨x,hx⟩
  exact h z.val z.property

end AlgebraicGeometry.SFT.Hom
