module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Galois
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
import OAI.NumberTheory.Transcendence.Geo.Point.Aff
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
import OAI.NumberTheory.Transcendence.Geo.Point.Density
import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# Galois descent for closed subschemes, especially in projective space
-/

open CategoryTheory Limits
namespace OAI.NumberTheory.Transcendence.Geo

open AlgebraicGeometry

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] [CharZero k] [IsAlgClosed K]
  {X Y : Scheme.{u}}

public theorem lifts_closed_joint {R : Type u} [CommRing R] (y : Sp R ⟶ Y)
    (i : X ⟶ Y) [IsClosedImmersion i]
    {J : Type*} {B : J → Type u} [∀ j, CommRing (B j)]
    (φ : ∀ j, R →+* B j) (hz : ∀ r, (∀ j, φ j r = 0) → r = 0)
    (h : ∀ j, ∃ x, x ≫ i = Sp.map (φ j) ≫ y) :
    ∃ x, x ≫ i = y := by
  let f := pullback.fst y i
  have : IsIso f := by
    apply IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
    apply Scheme.IdealSheafData.ext_of_isAffine
    rw [Scheme.Hom.ker_apply]
    apply le_bot_iff.mp
    intro r hr
    change f.appTop r = 0 at hr
    change r = 0
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).hom).injective
    rw [map_zero]
    apply hz
    intro j
    obtain ⟨x,hx⟩ := h j
    have eq : pullback.lift _ _ hx.symm ≫ f = Spec.map (CommRingCat.ofHom (φ j)) :=
      pullback.lift_fst ..
    change ((Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom (φ j)) r = 0
    rw [← Scheme.ΓSpecIso_naturality, ← eq, Scheme.Hom.comp_appTop, Category.assoc,
      CommRingCat.comp_apply, hr, map_zero]
  exact ⟨inv f ≫ pullback.snd _ _, by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

local notation "β" => Sp.map (algebraMap k K)

-- Variant of the joint epimorphism calculation in Galois, for lifting.
open Algebra.TensorProduct in
private lemma lifts_family {R : Type u} [CommRing R] (p : Sp R ⟶ Sp K) :
    ∃ (Z : Scheme.{u}) (l : Z ⟶ Sp K) (r : Z ⟶ Sp R) (g : (K ≃ₐ[k] K) → (Sp R ⟶ Z)),
      IsPullback l r β (p ≫ β) ∧
      (∀ σ, g σ ≫ l = p ≫ Sp.map σ.toAlgHom.toRingHom) ∧
      (∀ σ, g σ ≫ r = 𝟙 _) ∧
      ∀ {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] (y : Z ⟶ Y),
        (∀ σ, ∃ x, x ≫ i = g σ ≫ y) → ∃ x, x ≫ i = y := by
  obtain ⟨φ,rfl⟩ : ∃ φ, Sp.map φ = p :=
    ⟨_, congrArg Scheme.pt.hom (Sp.pt_toRingHom ⟨p⟩)⟩
  let := (φ.comp (algebraMap k K)).toAlgebra
  let j : K →ₐ[k] R := ⟨φ, fun _ => rfl⟩
  let G (σ : K ≃ₐ[k] K) := lift (j.comp σ.toAlgHom) (AlgHom.id k R) (fun _ _ => Commute.all ..)
  rw [← Sp.map_comp]
  refine ⟨_,_,_,fun σ => Sp.map (G σ).toRingHom, Sp.pb_tensor k K R, ?_, ?_, ?_⟩
  · intro σ; beta_reduce
    rw [← Sp.map_comp, ← Sp.map_comp]
    have e : (G σ).comp includeLeft = j.comp σ.toAlgHom := lift_comp_includeLeft ..
    exact congrArg Sp.map (congrArg AlgHom.toRingHom e)
  · intro σ; beta_reduce
    rw [← Sp.map_comp, ← Sp.map_id]
    have e : (G σ).comp includeRight = AlgHom.id k R := lift_comp_includeRight _ _ (fun _ _ => Commute.all ..)
    exact congrArg Sp.map (congrArg AlgHom.toRingHom e)
  · intro X Y i _ y
    exact lifts_closed_joint y i
      (fun σ => (G σ).toRingHom) (OAI.NumberTheory.Transcendence.Fields.tensor_zero_of_galois j)

/-- A Galois-invariant closed subscheme X ⊂ Y_K projecting
schematically densely to Y must be Y_K. -/
public theorem iso_closed_galois {Z : Scheme.{u}} {q : Y ⟶ Sp k}
    {b : Z ⟶ Y} {p : Z ⟶ Sp K} (h : IsPullback b p q β)
    (i : X ⟶ Z) [IsClosedImmersion i]
    [IsSchemeTheoreticallyDominant (i ≫ b)] [QuasiCompact (i ≫ b)]
    (hG : ∀ σ : K ≃ₐ[k] K, ∃ g : X ⟶ X,
      g ≫ i ≫ b = i ≫ b ∧ g ≫ i ≫ p = i ≫ p ≫ Sp.map σ.toAlgHom.toRingHom) :
    IsIso i := by
  have : Flat b := MorphismProperty.of_isPullback h.flip inferInstance
  let d := pullback.snd (i ≫ b) b
  suffices ∃ x, x ≫ i = d by
    obtain ⟨x,hx⟩ := this
    have := IsSchemeTheoreticallyDominant.of_precomp x i (by rw [hx]; unfold d; infer_instance)
    exact IsClosedImmersion.isIso_iff_ker_eq_bot.mpr i.ker_eq_bot
  refine i.lifts_of_pt d ?_
  intro R _ t
  let x := t.hom ≫ pullback.fst _ _
  let y := t.hom ≫ d
  have eq : x ≫ i ≫ b = y ≫ b := by simp [x,y,d,pullback.condition]
  obtain ⟨T,l,r,g,pb,gl,gr,joint⟩ := lifts_family (k := k) (x ≫ i ≫ p)
  obtain ⟨z,zb,zp⟩ := h.exists_lift (r ≫ x ≫ i ≫ b) l (by simp [h.w,pb.w])
  obtain ⟨z',hz⟩ := joint i z fun σ => by
    obtain ⟨a,ab,ap⟩ := hG σ
    refine ⟨x ≫ a, h.hom_ext ?_ ?_⟩
    · rw [Category.assoc, Category.assoc, ab, Category.assoc (g σ), zb,
        ← Category.assoc (g σ), gr, Category.id_comp]
    · simp [ap,zp,gl]
  obtain ⟨w,wl,wr⟩ := pb.exists_lift (y ≫ p) (𝟙 _) (by simpa [← h.w] using eq.symm =≫ q)
  refine ⟨⟨w ≫ z'⟩,Scheme.pt.ext (show (w ≫ z') ≫ i = y from ?_)⟩
  rw [Category.assoc,hz]
  exact h.hom_ext
    (by rw [Category.assoc,zb,←Category.assoc,wr,Category.id_comp,eq])
    (by rw [Category.assoc,zp,wl])

variable {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [IsAlgClosed K]
local notation "ι₀" => Sp.map (algebraMap k K)

/-- Descend a projective scheme with a compatible embedding. -/
public theorem desc_projective_galois
    (X : SFT (Sp K)) {ι : Type} [Finite ι] (j : X.X ⟶ PSpace ι)
    (hj : IsClosedImmersion (prod.lift X.π j))
    (g : (K ≃ₐ[k] K) → (X.X ⟶ X.X))
    (hπ : ∀ σ, g σ ≫ X.π = X.π ≫ Sp.map σ.toAlgHom.toRingHom)
    (hg : ∀ σ, g σ ≫ j = j) :
    ∃ (Y : SFT (Sp k)) (a : SFT.Cart ι₀ X Y),
      IsProjective Y.π ∧ ∀ σ, g σ ≫ a.hom = a.hom := by
  let f := prod.lift (X.π ≫ ι₀) j
  have : QuasiCompact (f ≫ prod.fst) := by simp only [f,prod.lift_fst]; infer_instance
  have : QuasiCompact f := .of_comp _ prod.fst
  let q := f.imageι ≫ prod.fst
  let s := f.imageι ≫ prod.snd
  have eq : prod.lift q s = f.imageι := by ext <;> simp [q,s]
  have w : f.toImage ≫ q = X.π ≫ ι₀ := by rw [Scheme.Hom.toImage_imageι_assoc]; exact prod.lift_fst ..
  have h (σ) : g σ ≫ f.toImage = f.toImage := by
    rw [← cancel_mono f.imageι, Category.assoc, f.toImage_imageι]
    have e : Sp.map σ.toAlgHom.toRingHom ≫ ι₀ = ι₀ := by
      rw [← Sp.map_comp]
      exact congrArg Sp.map (RingHom.ext fun x => σ.commutes x)
    rw [prod.comp_lift,hg,←Category.assoc,hπ,Category.assoc,e]
  have : IsSFT q := by unfold q; constructor
  refine ⟨⟨_,q⟩,⟨f.toImage,?_⟩,⟨ι,inferInstance,s,show IsClosedImmersion (prod.lift q s) from
    by rw [eq]; infer_instance⟩,h⟩
  let i := pullback.lift _ _ w
  let b := pullback.fst q ι₀
  let p := pullback.snd q ι₀
  let k' := prod.lift p (b ≫ s)
  have ib : i ≫ b = f.toImage := pullback.lift_fst ..
  have ip : i ≫ p = X.π := pullback.lift_snd ..
  have : IsSeparated p := by unfold p; infer_instance
  have : IsSeparated (k' ≫ prod.fst) := by simp only [k',prod.lift_fst]; infer_instance
  have : IsSeparated k' := .of_comp _ prod.fst
  have : IsClosedImmersion (i ≫ k') := by
    rw [prod.comp_lift, ip, ← Category.assoc, ib, Scheme.Hom.toImage_imageι_assoc]
    rw [prod.lift_snd]; exact hj
  have : IsClosedImmersion i := .of_comp _ k'
  have : IsSchemeTheoreticallyDominant (i ≫ b) := by rw [ib]; infer_instance
  have : QuasiCompact (i ≫ b) := by unfold b; infer_instance
  have : IsIso i := iso_closed_galois (b := b) (p := p) (.of_hasPullback q ι₀) i
    (fun σ => ⟨g σ, by rw [ib,h], by rw [ip,hπ,←Category.assoc,ip]⟩)
  exact .of_iso_pullback ⟨w⟩ (asIso i) ib ip

end OAI.NumberTheory.Transcendence.Geo

public section

namespace AlgebraicGeometry

export OAI.NumberTheory.Transcendence.Geo
  (desc_projective_galois)

end AlgebraicGeometry
