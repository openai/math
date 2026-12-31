module

public import OAI.NumberTheory.Langlands.Stored.Active
public import OAI.NumberTheory.Langlands.ActionA.ModData
public import OAI.NumberTheory.Langlands.AF.Scales

/-!
# Whole action extending active whisker

`Active.Zoom` extends premonoidal wiring to all objects of the target,
keeping right action by passive factors. No claims about left whiskering
a general arrow by general objects.

`ZoomKit` is an existence interface. The idea is rank scaling
and generation from full image arrows.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {N C : Ac} [Tensor N] [Abel C] [Measured C] {F : AF N C}

/-- An action scaling length and yielding a prescribed premonoidal calculus
on some wires. -/
structure Active.Zoom (A : Active F) (rank : N → ℝ) where
  act : ActionA C N
  coherent : act.Coherent
  scales (Y : N) : (act.right Y).Scales (rank Y)
  zip : ActionA.ModData (.regular N) act F
  wr {X X' : N} (f : Mor (F X) (F X')) (Y : N) :
    act.map f (aid Y) ≫ₐ (zip.move X' Y).hom = (zip.move X Y).hom ≫ₐ A.wr f Y

variable {S : Store} {A : Active F} {rank : N → ℝ}

/-- A move extended to the whole category. -/
structure Stored.ZoomMove (D : Stored S A) (Z : A.Zoom rank) (m : S.Move) where
  fn : ActionA.ModFun Z.act Z.act
  scales : fn.toAF.Scales 1
  here (X : N) : IsoA (fn (F X)) (F X)
  move {X X' : N} (f : Mor (F X) (F X')) :
    fn.map f ≫ₐ (here X').hom = (here X).hom ≫ₐ D.move m f
  whisk (X Y : N) :
    (fn.move (F X) Y).hom ≫ₐ fn.map (Z.zip.move X Y).hom ≫ₐ (here _).hom =
    Z.act.map (here X).hom (aid Y) ≫ₐ (Z.zip.move X Y).hom

/-- Existence of actions on quotients-of-wires categories. -/
class ZoomKit : Prop where
  exists_zoom {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] {F : AF N C}
    (A : Active F) (rank : N → ℝ)
    (cov : ∀ X : C, ∃ Y, ∃ f : Mor (F Y) X, f.Epic)
    (nn : ∀ X, 0 ≤ rank X)
    (scale : ∀ {X X'} (f : Mor (F X) (F X')) (Y : N),
      (len C).rk (A.wr f Y) = (len C).rk f * rank Y) : Nonempty (A.Zoom rank)
  exists_move {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] {F : AF N C}
    {S : Store.{0}} {A : Active F} {rank : N → ℝ}
    (D : Stored S A) (Z : A.Zoom rank)
    (cov : ∀ X : C, ∃ Y, ∃ f : Mor (F Y) X, f.Epic)
    (m : S.Move) : Nonempty (D.ZoomMove Z m)

end OAI.NumberTheory.Langlands
