module
public import OAI.NumberTheory.Langlands.PlayLaws
public import OAI.NumberTheory.Langlands.DG.Discrete

/-! # A criterion of module compatibility up to display

Work in H⁰ of enhanced functors.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow

open DG _root_.CategoryTheory
open scoped Ac

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {C D : DGCat.{0}} {A : Ac.{0}} [Tensor A]
    (s : Play C A) (t : Play D A) (i : Enh C D)

structure Cross where
  swap (a) : (t.obj a).comp i ≅ i.comp (s.obj a)
  natural {a b} (f : Mor a b) :
    preMap i (t.map f) ≫ (swap b).hom = (swap a).hom ≫ postMap i (s.map f)
  unit :
    (swap _).hom ≫ postMap i s.unit.hom =
      preMap i t.unit.hom ≫ eqToHom (by rw [DGCat.Obj.eta_comp, DGCat.Obj.comp_eta])
  assoc (a b) :
    eqToHom (DGCat.Obj.comp_assoc ..) ≫ postMap (t.obj b) (swap a).hom ≫
        eqToHom (DGCat.Obj.comp_assoc ..).symm ≫ preMap (s.obj a) (swap b).hom ≫
        eqToHom (DGCat.Obj.comp_assoc ..) ≫ postMap i (s.assoc a b).hom =
      preMap i (t.assoc a b).hom ≫ (swap _).hom

def word : List A → Enh C C
  | [] => C.eta
  | a::w => (s.obj a).comp (word w)

def Thin : Prop :=
  ∀ v w, (C ⇉ C).NoNeg (word s v) (word s w)

def lane (v w : List A) : Enh C D :=
  (word t w).comp (i.comp (word s v))

def Slim : Prop :=
  ∀ v w z u, (C ⇉ D).NoNeg (lane s t i v w) (lane s t i z u)

variable [Stable C] [Stable D]

abbrev Follows (s : ActionA C.triCat.ac A) : Type :=
  s.ModData t.action (acFunctor i.h)

def Backed (θ : Follows t i s.action) : Prop :=
  Slim s t i ∧ ∃ x : Cross s t i, ∀ a v, atV (x.swap a).hom v = (θ.move v a).hom

structure Promotion (e : Performance C A) where
  play : Play C A
  action : e.action = play.action
  coherent : play.Coherent
  thin : Thin play
  actor : play.obj = e.actor
  orch : play.orch = e.data

/-- Backing with fixed promotion across displays. -/
def Attested (e : Performance C A) (θ : Follows t i e.action) : Prop :=
  ∃ h : Nonempty (Promotion e), Backed h.some.play t i (h.some.action ▸ θ)

end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
