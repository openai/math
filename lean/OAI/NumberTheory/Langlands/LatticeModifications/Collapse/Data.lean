module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
public import OAI.NumberTheory.Langlands.DG.Whisk

/-!
# Sliding along a marked incline

Abstract part of a billing argument used both in the mesh estimate
and in passing payments down unpaid cubes, for Paper 5 (Glow/visibility).

An incline is simply a rational ray of translations (no coherence data).
Here we spell things out elementwise; the comparison maps themselves
needn't even be enhanced, though we often start with enhanced ones.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
attribute [local irreducible] DG.DGCat.instCategoryObj DG.DGCat.instPreadditiveObj
open CategoryTheory Limits DG


variable {C : DGCat.{0}}

/-- Rationale: move an object along a bill axis, towards relaxation.
We need distinguished marks whose action is witnessed along
the incline, as in `After`. -/
structure Incline (C : DGCat.{0}) where
  act : ℚ → Enh C C
  step ⦃a b : ℚ⦄ (_ : a ≤ b) : (act a).h ⟶ (act b).h
  refl a : step (a := a) le_rfl = 𝟙 _
  trans ⦃a b c⦄ (ab : a ≤ b) (bc : b ≤ c) : step ab ≫ step bc = step (ab.trans bc)
  zero : Nonempty ((act 0).h ≅ 𝟭 _)

namespace Incline

variable (R : Incline C) (m : Mark C)

abbrev ob (a : ℚ) := (R.act a).h.obj

/-- Applying mark at level a agrees with moving forward d units. -/
def After (d : ℚ) : Prop :=
  ∃ (h : 0 ≤ d) (i : ∀ a, (R.act a).h ⋙ m.h ≅ (R.act (a+d)).h),
    (∀ a X, m.arrow (R.ob a X) ≫ (i a).hom.app X =
      (R.step (a := a) (le_add_of_nonneg_right h)).app X) ∧
    (∀ a b (s : a ≤ b) X,
      m.h.map ((R.step s).app X) ≫ (i b).hom.app X =
      (i a).hom.app X ≫ (R.step (add_le_add_left s d)).app X)

end Incline

namespace Mark

/-- Apply mark after a diagram. -/
def on {K : Shape} (m : Mark C) (F : Diag K C) : F ⟶ m.T.comp F :=
  Aligned.adjust (preMap F m.s) (DGCat.Obj.eta_comp ..) rfl

theorem on_aligned {K : Shape} (m : Mark C) (F : Diag K C) :
    Aligned (m.on F) (preMap F m.s) :=
  Aligned.adj ..

theorem atV_on {K : Shape} (m : Mark C) (F : Diag K C) (x : K.Obj) :
    atV (m.on F) x = m.arrow (F.ob x) := by
  apply Aligned.eq
  exact ((on_aligned ..).vertex _).trans (Aligned.of_eq (atV_preMap ..))

/-- Apply mark before a functor. -/
def before {D : DGCat.{0}} (m : Mark C) (F : Enh C D) : F ⟶ F.comp m.T :=
  Aligned.adjust (postMap F m.s) (DGCat.Obj.comp_eta ..) rfl

theorem before_aligned {D : DGCat.{0}} (m : Mark C) (F : Enh C D) :
    Aligned (m.before F) (postMap F m.s) :=
  Aligned.adj ..

theorem atV_before {D : DGCat.{0}} (m : Mark C) (F : Enh C D) (X : C.Obj) :
    atV (m.before F) X = F.h.map (m.arrow X) := by
  apply Aligned.eq
  exact ((before_aligned ..).vertex _).trans (Aligned.of_eq (atV_postMap ..))

end Mark

/-- Enhanced incline (still only a functor on the ordinary poset, no higher coherences). -/
structure Gradient (C : DGCat.{0}) where
  act : ℚ → Enh C C
  step ⦃a b : ℚ⦄ (_ : a ≤ b) : act a ⟶ act b
  refl a : step (a := a) le_rfl = 𝟙 _
  trans ⦃a b c⦄ (ab : a ≤ b) (bc : b ≤ c) : step ab ≫ step bc = step (ab.trans bc)
  zero : Nonempty (act 0 ≅ C.eta)

namespace Gradient

variable (G : Gradient C) (m : Mark C) (d : ℚ)

/-- Compatibility with applying mark afterwards. -/
def After : Prop :=
  ∃ (h : 0 ≤ d) (i : ∀ a, m.T.comp (G.act a) ≅ G.act (a+d)),
    (∀ a, m.on (G.act a) ≫ (i a).hom = G.step (a := a) (le_add_of_nonneg_right h)) ∧
    ∀ a b (s : a ≤ b),
      postMap m.T (G.step s) ≫ (i b).hom =
        (i a).hom ≫ G.step (add_le_add_left s d)

/-- Compatibility with applying mark beforehand. -/
def Before : Prop :=
  ∃ (h : 0 ≤ d) (i : ∀ a, (G.act a).comp m.T ≅ G.act (a+d)),
    (∀ a, m.before (G.act a) ≫ (i a).hom = G.step (a := a) (le_add_of_nonneg_right h)) ∧
    ∀ a b (s : a ≤ b),
      preMap m.T (G.step s) ≫ (i b).hom =
        (i a).hom ≫ G.step (add_le_add_left s d)

end Gradient
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse
