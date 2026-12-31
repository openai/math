module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Deck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Global

/-!
# Global module sections and the Deck action
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

namespace Deck

universe u
variable {R : Type*} [CommRing R] {G : Type} [Group G] (S : Deck D G)
variable {P Q : S.quot.Testᵒᵖ ⥤ ModuleCat.{u} R}

/-- Restrict a presheaf upstairs. -/
abbrev upstairs {C : Type*} [Category* C] (P : S.quot.Testᵒᵖ ⥤ C) :=
  S.incl.functor.op ⋙ P

private theorem naturalUp (x : Γₘ (S.upstairs P)) (f : X ⟶ Y) :
    P.map (S.incl.map f).op (x.app Y) = x.app X := x.natural f

/-- The right pullback action on sections upstairs. -/
def pull (g : G) : Γₘ (S.upstairs P) →ₗ[R] Γₘ (S.upstairs P) where
  toFun x := Γₘ.mk (fun X => P.map (S.shift g X).op (x.app ((S.move g).obj X)))
    fun {X Y} f => by
      have h := congrArg (fun a => P.map (a.op) (x.app ((S.move g).obj Y))) (S.natural g f)
      dsimp only at h
      erw [op_comp, op_comp, P.map_comp, P.map_comp, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, naturalUp] at h
      exact h
  map_add' _ _ := Γₘ.ext fun X => (P.map (S.shift g X).op).hom.map_add _ _
  map_smul' _ _ := Γₘ.ext fun X => (P.map (S.shift g X).op).hom.map_smul _ _


theorem pull_app (g) (x : Γₘ (S.upstairs P)) (X) :
    (S.pull g x).app X = P.map (S.shift g X).op (x.app ((S.move g).obj X)) := rfl

theorem pull_at (g) (f : S.incl.obj X ⟶ S.incl.obj Y) (h : S.tag f = g)
    (x : Γₘ (S.upstairs P)) :
    (S.pull g x).app X = P.map f.op (x.app Y) := by
  obtain ⟨l,rfl⟩ := S.factor _ f h
  erw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, naturalUp]
  rfl

@[simp] theorem pull_one (x : Γₘ (S.upstairs P)) : S.pull 1 x = x := by
  ext X
  erw [S.pull_at 1 (𝟙 _) (tag_id ..), op_id, P.map_id]
  rfl

theorem pull_mul (g h) (x : Γₘ (S.upstairs P)) : S.pull (g * h) x = S.pull h (S.pull g x) := by
  ext X
  rw [S.pull_at _ (S.shift h X ≫ S.shift g _) (by simp), op_comp, Functor.map_comp]
  rfl

theorem pull_map (g) (η : P ⟶ Q) (x : Γₘ (S.upstairs P)) :
    S.pull g (Γₘ.map (Functor.whiskerLeft S.incl.functor.op η) x) =
      Γₘ.map (Functor.whiskerLeft S.incl.functor.op η) (S.pull g x) :=
  Γₘ.ext fun X =>
    ConcreteCategory.congr_hom (η.naturality (S.shift g X).op).symm
      (x.app ((S.move g).obj X))

theorem pull_res (g) (x : Γₘ P) :
    S.pull g (Γₘ.res S.incl.functor x) = Γₘ.res S.incl.functor x :=
  Γₘ.ext fun X => x.natural (S.shift g X)


/-- Invariant vectors of an action. -/
def fixed {M : Type*} [AddCommGroup M] [Module R M] (a : G → (M →ₗ[R] M)) : Submodule R M where
  carrier := {x | ∀ g, a g x = x}
  zero_mem' := fun _ => map_zero _
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' _ _ hx g := by rw [map_smul, hx g]

/-- Descent isomorphism. -/
def invariants (P : S.quot.Testᵒᵖ ⥤ ModuleCat.{u} R) :
    Γₘ P ≃ₗ[R] fixed (S.pull (P := P)) where
  __ := (Γₘ.res S.incl.functor).codRestrict (fixed (S.pull (P := P)))
    (fun x g => S.pull_res g x)
  invFun x :=
    Γₘ.mk (fun X => x.val.app (S.up X)) fun {X Y} f => by
      have h := S.pull_at (X := S.up X) (Y := S.up Y) _ f rfl x.val
      erw [x.property (S.tag f)] at h
      exact h.symm
  left_inv _ := rfl
  right_inv _ := rfl

/-- A convenient form for twist computations. -/
def invariantsEquiv {M : Type*} [AddCommGroup M] [Module R M] (a : G → (M →ₗ[R] M))
    (e : M ≃ₗ[R] Γₘ (S.upstairs P)) (h : ∀ g x, e (a g x) = S.pull g (e x)) :
    Γₘ P ≃ₗ[R] fixed a :=
  (S.invariants P).trans
    (e.ofSubmodules _ _ (by
      ext y
      obtain ⟨x, rfl⟩ := e.surjective y
      change e x ∈ e '' (fixed a) ↔ _
      rw [Set.mem_image_iff_of_inverse e.symm_apply_apply e.apply_symm_apply, e.symm_apply_apply]
      change (∀ g, a g x = x) ↔ ∀ g, S.pull g (e x) = e x
      exact forall_congr' fun g => by rw [← h, e.injective.eq_iff])).symm

end Deck

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
