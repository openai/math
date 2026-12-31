module

public import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Factorization capsule
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Torsion

open CategoryTheory
open Limits


/-- Witness version of a triangle splitting of a period pair.

Thus in any cuts, when `X` is in the heart, so are `T` and `S` forced to be,
and `inc` exhibits `T` as the image of f in that heart, since these
triangles are short exact sequences.

We use such splittings in one triangulated category to see the image
simultaneously over many cuts, including under triangulated functors to
many evaluation categories (e.g. plate presentations in derived wire
categories, with the *original* year's Mint lift). -/
structure Slit (C : TriCat.{0}) {X : C} (f g : X ⟶ X) where
  T : C
  S : C
  inc : T ⟶ X
  proj : X ⟶ S
  other : S ⟶ X
  onto : X ⟶ T
  tri : C.tri inc proj
  other_tri : C.tri other onto
  factor : onto ≫ inc = f
  reverse : proj ≫ other = g

variable {C : TriCat.{0}} {X X' : C} {f g : X ⟶ X} {f' g' : X' ⟶ X'}

namespace Slit

variable (a : Slit C f g) (b : Slit C f' g')

/-- Induction to these images and their quotients, from all ambient maps keeping the image.
The action on the image agrees iff the maps after `f` agree.
The induced maps are automatically compatible with composition. -/
structure Functorial : Prop where
  induces (h : X ⟶ X') : f ≫ h ≫ g' = 0 →
    (∃! k : a.T ⟶ b.T, a.inc ≫ h = k ≫ b.inc) ∧
    (∃! k : a.S ⟶ b.S, a.proj ≫ k = h ≫ b.proj)
  agrees (h h' : X ⟶ X') : f ≫ h = f ≫ h' ↔ a.inc ≫ h = a.inc ≫ h'
  quotient_agrees (h h' : X ⟶ X') : h ≫ g' = h' ≫ g' ↔ h ≫ b.proj = h' ≫ b.proj

variable {P : Cuts C} {p : ℝ}

def In (a : Slit C f g) (P : Cuts C) (p : ℝ) : Prop :=
  P.Ioc p (p+1) X ∧ P.Ioc p (p+1) a.T ∧ P.Ioc p (p+1) a.S

theorem functorial_in (u : a.In P p) (v : b.In P p) : a.Functorial b := by
  have A (h h' : X ⟶ X') : f ≫ h = f ≫ h' ↔ a.inc ≫ h = a.inc ≫ h' := by
    conv_lhs => rw [← a.factor, Category.assoc, Category.assoc]
    exact ⟨P.desc_ext a.other_tri u.2.2.1 v.1.2, congrArg (a.onto ≫ ·)⟩
  have B (h h' : X ⟶ X') : h ≫ g' = h' ≫ g' ↔ h ≫ b.proj = h' ≫ b.proj := by
    conv_lhs => rw [← b.reverse, ← Category.assoc, ← Category.assoc]
    exact ⟨P.lift_ext b.other_tri v.2.1.2 u.1.1, congrArg (· ≫ b.other)⟩
  refine ⟨fun h e => ?_, A, B⟩
  have d : (a.inc ≫ h) ≫ b.proj = 0 := by
    apply P.lift_ext b.other_tri v.2.1.2 u.2.1.1
    rw [zero_comp, Category.assoc, b.reverse, Category.assoc]
    exact ((A _ 0).mp (e.trans comp_zero.symm)).trans comp_zero
  constructor
  · obtain ⟨k,w⟩ := b.tri.lift d
    exact ⟨k,w.symm,fun _ e => P.lift_ext b.tri v.2.2.2 u.2.1.1 (e.symm.trans w.symm)⟩
  · rw [Category.assoc] at d
    obtain ⟨k,w⟩ := a.tri.desc d
    exact ⟨k,w,fun _ e => P.desc_ext a.tri u.2.1.1 v.2.2.2 (e.trans w.symm)⟩

end Slit
end Torsion
end OAI.NumberTheory.Langlands.LatticeModifications
