module

public import OAI.NumberTheory.Langlands.AG.Limits
public import OAI.NumberTheory.Langlands.AG.AffSpace.Affine
public import OAI.NumberTheory.Langlands.AG.Away
public import Mathlib.RingTheory.RingHom.FiniteType
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.LocalProperties.Reduced

/-!
# Universal reduced affine test

Small representability toolbox for affine invariant ideals used in Taxes.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Braid
open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {X Y : Space k}

/-- The space (even after base change to any reduced finite-type affine) has
a universal point over a reduced finite-type affine. -/
def Haven (X : Space k) : Prop :=
  ∀ (A : CommAlgCat.{0} k), IsReduced A → Algebra.FiniteType k A →
    ∃ B : CommAlgCat.{0} k, ∃ i : A ⟶ B, ∃ x : X B,
      IsReduced B ∧ Algebra.FiniteType k B ∧
        (∀ {C} (j : A ⟶ C) (y : X C), ∃ f, i ≫ f = j ∧ X.map f x = y) ∧
        ∀ {C} (f g : B ⟶ C), i ≫ f = i ≫ g → X.map f x = X.map g x → f = g

namespace Haven

open AffSpace in
lemma affineSpace (ι : Type) [Finite ι] : Haven (AffSpace (pt k) ι) := by
  intro A r t
  have h := (Space.isIso_iff_bijective (ofSpec A ι)).mp inferInstance
  refine ⟨Poly A ι, polyMap A ι, ((), MvPolynomial.X), ?_, ?_, ?_, ?_⟩
  · exact inferInstanceAs (IsReduced (MvPolynomial ι A))
  · change Algebra.FiniteType k (MvPolynomial ι A)
    exact t.trans inferInstance
  · intro C j y
    obtain ⟨f,hf⟩ := (h C).2 (j,y.2)
    exact ⟨f,congrArg Prod.fst hf,Prod.ext rfl (by have := congrArg Prod.snd hf; exact this)⟩
  · intro C f g eq e
    exact (h C).1 (Prod.ext eq (by have := congrArg Prod.snd e; exact this))

lemma prod (hx : Haven X) (hy : Haven Y) : Haven (X ×ₛ Y) := by
  intro A r t
  obtain ⟨B,i,x,r',t',p,q⟩ := hx A r t
  obtain ⟨D,j,y,hr,ht,s,u⟩ := hy B r' t'
  refine ⟨D,i ≫ j,(X.map j x,y),hr,ht,?_,?_⟩
  · intro C a z
    obtain ⟨b,hb,hx⟩ := p a z.1
    obtain ⟨f,hf,hy⟩ := s b z.2
    refine ⟨f,by rw [Category.assoc,hf,hb],Prod.ext ?_ hy⟩
    rwa [← hf,X.map_comp] at hx
  · intro C f g eq e
    refine u f g (q _ _ ?_ ?_) (congrArg Prod.snd e)
    · simpa using eq
    rw [X.map_comp,X.map_comp]
    exact congrArg Prod.fst e

lemma principal (hy : Haven Y) (m : X ⟶ Y)
    (inj : ∀ {A}, Function.Injective (m.app (A := A)))
    (cut : ∀ {B} (y : Y B), ∃ b : B, ∀ {C} (g : B ⟶ C),
      (∃ x, m.app x = Y.map g y) ↔ IsUnit (g b)) : Haven X := by
  intro A r t
  obtain ⟨B,i,y,hr,ht,p,q⟩ := hy A r t
  obtain ⟨b,hb⟩ := cut y
  obtain ⟨x,hx⟩ := (hb (toAway b)).mpr (isUnit_toAway b)
  refine ⟨_,i ≫ toAway b,x,?_,?_,?_,?_⟩
  · exact inferInstanceAs (IsReduced (Localization.Away b))
  · change Algebra.FiniteType k (Localization.Away b)
    exact ht.trans inferInstance
  · intro C j z
    obtain ⟨g,hg,e⟩ := p j (m.app z)
    obtain ⟨f,hf⟩ := exists_liftAway b g ((hb g).mp ⟨z,e.symm⟩)
    refine ⟨f,by rw [Category.assoc,hf,hg],inj ?_⟩
    rw [m.naturality,hx,← Y.map_comp,hf,e]
  · intro C f g eq e
    refine (cancel_epi (toAway b)).1 (q _ _ (by simpa using eq) ?_)
    rw [Y.map_comp,Y.map_comp,← hx,← m.naturality,← m.naturality,e]

lemma absolute (h : Haven X) :
    ∃ B : CommAlgCat.{0} k, Algebra.FiniteType k B ∧ Nonempty (Spec B ≅ X) := by
  obtain ⟨B,i,x,-,t,p,q⟩ := h (.of k k) (inferInstanceAs (IsReduced k))
    (inferInstanceAs (Algebra.FiniteType k k))
  have : IsIso (ofPoint x) := by
    rw [Space.isIso_iff_bijective]
    intro C
    constructor
    · intro f g eq
      refine q f g (CommAlgCat.hom_ext ?_) eq
      change (_ : k →ₐ[k] C) = _
      exact Subsingleton.elim _ _
    · intro y
      obtain ⟨f,-,hf⟩ := p (CommAlgCat.ofHom (Algebra.ofId k C)) y
      exact ⟨f,hf⟩
  exact ⟨B,t,⟨asIso (ofPoint x)⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Braid.Haven
