module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Resm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SitesView
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Extend

/-! Comparing sheaves presented by generators and nulls. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites

universe u v
variable {k l m : Type} [CommRing k] [CommRing l] [CommRing m]
  {C : Display k} {D : Display l} {E : Display m}
  {e : Retag k l} {e' : Retag k m} {A : Type} [Ring A]
  {F : D.Testᵒᵖ ⥤ ModuleCat.{1} A} {G : E.Testᵒᵖ ⥤ ModuleCat.{1} A}

structure Record (F : D.Testᵒᵖ ⥤ ModuleCat.{1} A) where
  sheaf : Presheaf.IsSheaf D.J F
  raw : D.Test → Type u
  [add (X) : AddCommGroup (raw X)]
  [module' (X) : Module A (raw X)]
  map {X Y} (f : Y ⟶ X) : raw X → raw Y
  null {X} : raw X → Prop
  π (X) : raw X →ₗ[A] VAt F X
  natural {X Y} (f : Y ⟶ X) (x) : resm F f (π X x) = π Y (map f x)
  surj {X} (x : VAt F X) : Locally X (fun Y f => ∃ y, π Y y = resm F f x)
  kill {X x} : null x → π X x = 0
  ker {X x} : π X x = 0 → Locally X (fun _ f => null (map f x))

attribute [instance] Record.add Record.module'

variable (P : Record.{u} F) (Q : Record.{v} G)
  (L : View e C D) (R : View e' C E)

structure Match where
  change (X) : P.raw (L.obj X) ≃ₗ[A] Q.raw (R.obj X)
  natural {X Y} (f : Y ⟶ X) (x) :
    change Y (P.map (L.map f) x) = Q.map (R.map f) (change X x)
  null {X x} : P.null x ↔ Q.null (change X x)

namespace Match

variable {P Q L R} (M : Match P Q L R)

def symm : Match Q P R L where
  change X := (M.change X).symm
  natural f _ := (M.change _).injective (by simp [M.natural])
  null := by intro X x; rw [M.null]; simp

variable [IsSite C] [IsSite D] [IsSite E] [IsSiteView L] [IsSiteView R]

omit [IsSiteView L] [IsSite E] in
theorem lift : ∃ p : L.functor.op ⋙ F ⟶ R.functor.op ⋙ G,
    ∀ X x, appm p X (P.π (L.obj X) x) = Q.π (R.obj X) (M.change X x) := by
  refine extendLinear (F := L.functor.op ⋙ F) (fun X => P.raw (L.obj X)) (fun _ => P.π _)
    (fun X => (Q.π _).comp (M.change X).toLinearMap)
    (R.isSheaf Q.sheaf) (fun _ x => L.comapLocally (P.surj x)) ?_ ?_
  · intro X x h
    refine Locally.eqm (R.isSheaf Q.sheaf)
      ((L.comapLocally (P.ker h)).mono fun Y f hf => ?_)
    rw [map_zero]
    exact (Q.natural (R.map f) (M.change X x)).trans (Q.kill (by rw [← M.natural]; exact M.null.mp hf))
  · exact fun X Y f x => ⟨_, P.natural ..,
      (Q.natural ..).trans (congrArg _ (M.natural f x).symm)⟩

private theorem inverse (X) (x) :
    appm M.symm.lift.choose X (appm M.lift.choose X x) = x := by
  refine Locally.eqm (L.isSheaf P.sheaf) ((L.comapLocally (P.surj x)).mono ?_)
  rintro Y f ⟨t, ht⟩
  rw [resm_appm, resm_appm]
  change P.π _ t = resm (L.functor.op ⋙ F) f x at ht
  rw [← ht, M.lift.choose_spec, M.symm.lift.choose_spec]
  exact congrArg _ ((M.change Y).symm_apply_apply _)

/-- The induced sheaf comparison. -/
@[no_expose] def equiv (X) : VAt F (L.obj X) ≃ₗ[A] VAt G (R.obj X) where
  __ := appm M.lift.choose X
  invFun := appm M.symm.lift.choose X
  left_inv := inverse M X
  right_inv := inverse M.symm X

theorem equiv_π (X x) : M.equiv X (P.π _ x) = Q.π _ (M.change X x) :=
  M.lift.choose_spec ..

theorem res_equiv {X Y} (f : Y ⟶ X) (x) :
    resm G (R.map f) (M.equiv X x) = M.equiv Y (resm F (L.map f) x) :=
  resm_appm M.lift.choose f x

