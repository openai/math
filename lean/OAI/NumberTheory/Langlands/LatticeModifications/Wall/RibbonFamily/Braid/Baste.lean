module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Braid.Haven
public import OAI.NumberTheory.Langlands.AG.QIdeal.Basic
public import OAI.NumberTheory.Langlands.AG.SpaceBase
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Reduced ideal of a closed subset

Works on an ordinary affine finite type space. Stability on closed points
against a family of endomorphisms implies stability of this *ideal*, if the
acting family admits universal reduced tests as in Haven.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Braid
open _root_.CategoryTheory AG Space PrimeSpectrum
open scoped Ideal.Quotient

variable {k : Type} [Field k] {X G : Space k} {A B : CommAlgCat.{0} k}

private def Cut (Z : Set X.Pt) (I : QIdeal X) : Prop :=
  I.FG ∧ I.vanishing = Z ∧
    ∀ {A} (x : X A), I.val x = ⊥ →
      ∃ D : CommAlgCat.{0} k, ∃ z : X D, ∃ f : D ⟶ A,
        IsReduced D ∧ Algebra.FiniteType k D ∧ I.val z = ⊥ ∧ X.map f z = x

set_option backward.isDefEq.respectTransparency.types false in
private lemma cut_exists (hx : Haven X) {Z : Set X.Pt} (hc : IsClosed Z) :
    ∃ I, Cut Z I := by
  obtain ⟨A, ft, ⟨e⟩⟩ := hx.absolute
  let u := e.hom.app (𝟙 A)
  have hu {B} (x : X B) : X.map (e.inv.app x) u = x := by
    simp [u, ← e.hom.naturality]
  let S := point u ⁻¹' Z
  let J := vanishingIdeal S
  have j : zeroLocus (J : Set A) = S :=
    (zeroLocus_vanishingIdeal_eq_closure S).trans (hc.preimage (continuous_point u)).closure_eq
  let I : QIdeal X := {
    val := fun x => J.map (e.inv.app x).hom
    naturality := by
      intro B C f x
      rw [e.inv.naturality, Spec_map]
      exact (Ideal.map_map (I := J) (e.inv.app x).hom.toRingHom f.hom.toRingHom).symm
  }
  refine ⟨I, ?_, ?_, ?_⟩
  · intro B x
    have := Algebra.FiniteType.isNoetherianRing k A
    exact Ideal.FG.map (IsNoetherian.noetherian J) (e.inv.app x).hom.toRingHom
  · ext p
    cases p with
    | point B x p =>
      rw [I.mem_vanishing]
      refine (Ideal.map_le_iff_le_comap).trans ?_
      change primeMap (e.inv.app x) p ∈ zeroLocus (J : Set A) ↔ _
      rw [j]
      change point u _ ∈ Z ↔ _
      rw [← point_map, hu]
  · intro B x hx
    let Q : CommAlgCat k := .of k (A ⧸ J)
    let p : A ⟶ Q := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J)
    have hk := (Ideal.map_eq_bot_iff_le_ker _).mp hx
    let g : Q ⟶ B := CommAlgCat.ofHom
      (Ideal.Quotient.liftₐ J (e.inv.app x).hom (fun _ h => hk h))
    have e' : p ≫ g = e.inv.app x := rfl
    refine ⟨Q,e.hom.app p,g,?_,?_,?_,?_⟩
    · exact J.isRadical_iff_quotient_reduced.mp (isRadical_vanishingIdeal S)
    · exact inferInstanceAs (Algebra.FiniteType k (A ⧸ J))
    · change J.map (e.inv.app _).hom = _
      rw [show e.inv.app (e.hom.app p) = p by simp]
      exact J.map_quotient_self
    · rw [← e.hom.naturality,Spec_map,e']
      simp

variable [IsAlgClosed k]

private lemma zero_of_base [Algebra.FiniteType k A] [IsReduced A] (J : Ideal A)
    (h : ∀ f : A ⟶ baseAlg k, J.map f.hom = ⊥) : J = ⊥ := by
  have jac : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  apply bot_unique
  have red : (⊥ : Ideal A).IsRadical := Ideal.isRadical_bot
  rw [← isJacobsonRing_iff.mp jac ⊥ red]
  apply le_sInf
  rintro m ⟨-,hm⟩
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let j : A ⧸ m →ₐ[k] k := IsAlgClosed.lift
  let f : A ⟶ baseAlg k := CommAlgCat.ofHom (j.comp (Ideal.Quotient.mkₐ k m))
  intro a ha
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply j.injective
  rw [map_zero]
  exact (Ideal.map_eq_bot_iff_le_ker _).mp (h f) ha

public lemma stable_cut (hx : Haven X) (hg : Haven G)
    (α : G ×ₛ X ⟶ X) {Z : Set X.Pt} (hc : IsClosed Z)
    (hs : ∀ (x : X (baseAlg k)) (g : G (baseAlg k)), point x ⊥ ∈ Z →
      point (α.app (g,x)) ⊥ ∈ Z) :
    ∃ I : QIdeal X, I.FG ∧ I.vanishing = Z ∧
      ∀ {A} (x : X A) (g : G A), I.val x = ⊥ → I.val (α.app (g,x)) = ⊥ := by
  obtain ⟨I,fg,rfl,h⟩ := cut_exists hx hc
  refine ⟨I,fg,rfl,?_⟩
  intro A x g e
  obtain ⟨D,z,f,r,t,hz,rfl⟩ := h x e
  obtain ⟨B,i,b,rb,tb,p,-⟩ := hg D r t
  obtain ⟨l,rfl,rfl⟩ := p f g
  have hz' : I.val (α.app (b,X.map i z)) = ⊥ := by
    apply zero_of_base
    intro m
    erw [← I.naturality, ← α.naturality]
    apply bot_unique
    refine hs _ _ ?_
    rw [I.mem_vanishing]
    change I.val (X.map m (X.map i z)) ≤ _
    rw [I.naturality,I.naturality,hz,Ideal.map_bot,Ideal.map_bot]
    exact bot_le
  rw [X.map_comp]
  change I.val (α.app ((G ×ₛ X).map l (b,X.map i z))) = ⊥
  erw [α.naturality,I.naturality,hz',Ideal.map_bot]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Braid
