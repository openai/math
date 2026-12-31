module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Sibling
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Homecoming
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast

/-! # Siblings count -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Sibling

open _root_.CategoryTheory DG PIT

attribute [local instance] haveCanvasLaw haveCastLaw

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Port K T} {m : Seal.Mode} {e : P.Extension}
variable (z : P.Sibling m e)

/-- The needed account rules at any sealing mode. -/
structure Counts : Prop where
  old {a b} (f : P.Old a b) (g : P.Edge a b) :
    g.shoot = f.shoot → z.arrow g = P.due m f
  comp {a b c} (f : P.Edge a b) (g : P.Edge b c) (w : P.Edge a c) :
    P.Same w.shoot (f.shoot.seq g.shoot) → z.arrow w = z.arrow f ≫ z.arrow g
  zero {a b} (f : P.Edge a b) : P.Same f.shoot 0 → z.arrow f = 0
  agree {a b} (f g : P.Edge a b) : P.Same f.shoot g.shoot → z.arrow f = z.arrow g
  add {a b} (f g w : P.Edge a b) :
    P.Same w.shoot (f.shoot + g.shoot) → z.arrow w = z.arrow f + z.arrow g
  id {a} (f : P.Edge a a) : f.shoot = Shoot.id _ _ → z.arrow f = 𝟙 _

theorem counts {b} (v : P.bill.Production P.F.cone b) (h : e.Accounted) :
    z.Counts := by
  have a : P.Family m :=
    ⟨v.valid.ready, v.valid.tiny m, ⟨fun _ => Complex.I,fun _ => by simp⟩⟩
  refine ⟨fun f g => a.old z h f g,?_,fun f h₁ => a.zero z h (h.zero f h₁),
    fun f g h₁ => a.agree z h (h.agree f g h₁),?_,?_⟩
  · intro _ _ _ f g w l
    refine a.unique (links_arrow a.home h z w) ?_
    rw [h.comp f g w l]
    exact (links_arrow a.home h z f).comp (links_arrow a.home h z g)
  · intro _ _ f g w l
    refine a.unique (links_arrow a.home h z w) ?_
    rw [h.add f g w l]
    have p := links_arrow a.home h z f
    have q := links_arrow a.home h z g
    unfold Family.Runs
    unfold Cross at p q ⊢
    rw [Functor.map_add, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, p, q]
  · intro _ f l
    refine a.unique (links_arrow a.home h z f) ?_
    rw [h.id f l]
    unfold Family.Runs Cross
    simp

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Sibling
