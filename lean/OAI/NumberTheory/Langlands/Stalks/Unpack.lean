module

public import OAI.NumberTheory.Langlands.Stalks.Abel
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.TensorTransformations

/-!
# Unpack functors into germs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Stalks

open scoped Ac
open Filter

variable {I : Type} {l : Filter I} {C D : I → Ac.{0}}


variable {X Y Z X' Y' : Cat l C}
variable {f g : Mor X Y} {F G : ∀ i, Mor (X i) (Y i)}

def Rep (f : Mor X Y) (F : ∀ i, Mor (X i) (Y i)) : Prop := mk F = f

theorem shows (f : Mor X Y) : Rep f (rep f) := mk_rep _

theorem represents (F : ∀ i, Mor (X i) (Y i)) : Rep (X := X) (mk F) F := rfl

theorem idRep (X : Cat l C) : Rep (aid X) (fun _ => aid _) := rfl

namespace Rep

theorem eq (h : Rep f F) (k : Rep g G) (e : f = g) : ∀ᶠ i in l, F i = G i :=
  mk_eq.mp ((Eq.trans h e).trans (Eq.symm k))

theorem isIso (h : Rep f F) (e : f.IsIso) : ∀ᶠ i in l, (F i).IsIso :=
  isIso_mk.mp ((Eq.symm h) ▸ e)

theorem add (h : Rep f F) (k : Rep g G) :
    Rep (f + g) (fun i => F i + G i) :=
  congrArg₂ (· + ·) h k

theorem seq {g : Mor Y Z} {G} (h : Rep f F) (k : Rep g G) :
    Rep (f ≫ₐ g) (fun i => F i ≫ₐ G i) :=
  congrArg₂ (· ≫ₐ ·) h k

theorem short [∀ i, Abel (C i)] {g : Mor Y Z} {G}

    (h : Rep f F) (k : Rep g G) (e : ShortExactA f g) :
    ∀ᶠ i in l, ShortExactA (F i) (G i) :=
  short_mk.mp ((Eq.symm h) ▸ (Eq.symm k) ▸ e)

variable [∀ i, Tensor (C i)]

theorem tensor {g : Mor X' Y'} {G} (h : Rep f F) (k : Rep g G) :
    Rep (f ⊗ₐ g) (fun i => F i ⊗ₐ G i) :=
  congrArg₂ (· ⊗ₐ ·) h k

theorem map [∀ i, Tensor (D i)] (h : Rep f F) (t : ∀ i, TFun (C i) (D i)) :
    Rep ((map t).map f) (fun i => (t i).map (F i)) :=
  congrArg (Stalks.map t).map h

theorem assoc (X Y Z : Cat l C) : Rep (tAssoc X Y Z).hom (fun _ => (tAssoc ..).hom) := rfl

theorem braid (X Y : Cat l C) : Rep (tBraid X Y).hom (fun _ => (tBraid ..).hom) := rfl

theorem lunit (X : Cat l C) : Rep (tLUnit X).hom (fun _ => (tLUnit ..).hom) := rfl

theorem runit (X : Cat l C) : Rep (tRUnit X).hom (fun _ => (tRUnit ..).hom) := rfl

end Rep

abbrev Fixed (l : Filter I) (A : Ac.{0}) := Cat l (fun _ => A)

variable {A B : Ac.{0}} [Tensor A] [Tensor B]

@[instance_reducible]
def constant (l : Filter I) (A : Ac.{0}) [Tensor A] : TFun A (Fixed l A) :=
  point fun _ => TFun.id A

@[instance_reducible]
def unpack (t : TFun A (Fixed l B)) : ETFun l A B where

  obj X := t X
  map f := rep (t.map f)
  map_aid X := (shows _).eq (idRep _) (t.map_aid X)
  map_add f g := (shows _).eq ((shows _).add (shows _)) (t.map_add f g)
  map_seq f g := (shows _).eq ((shows _).seq (shows _)) (t.map_seq f g)
  mul X Y := rep (t.mul X Y).hom
  unit := rep t.unit.hom
  iso_mul X Y := (shows _).isIso (t.mul X Y).hom_isIso
  iso_unit := (shows _).isIso t.unit.hom_isIso
  mul_nat f g := Rep.eq (((shows _).tensor (shows _)).seq (shows _))
    ((shows _).seq (shows _)) (t.mul_nat f g)
  assoc X Y Z := Rep.eq
    (((shows _).tensor (idRep _)).seq ((shows _).seq (shows _)))
    ((Rep.assoc ..).seq (((idRep _).tensor (shows _)).seq (shows _)))
    (t.assoc X Y Z)
  braid X Y := Rep.eq ((shows _).seq (shows _)) ((Rep.braid ..).seq (shows _)) (t.braid X Y)
  lunit X := Rep.eq (((shows _).tensor (idRep _)).seq ((shows _).seq (shows _)))
    (Rep.lunit _) (t.lunit X)
  runit X := Rep.eq (((idRep _).tensor (shows _)).seq ((shows _).seq (shows _)))
    (Rep.runit _) (t.runit X)

theorem unpack_exact [Abel A] [Abel B] {t : TFun A (Fixed l B)}
    (h : t.Exact) : (unpack t).Exact := by
  intro _ _ _ _ _ e
  exact (shows _).short (shows _) (h e)

namespace Unback

variable {s : TFun A B} {t : TFun B (Fixed l A)} (e : TI (s.seq t) (constant l A))

def back (X : A) (i) : Mor (t (s X) i) X := rep (e.app X).hom i

theorem iso (X : A) : ∀ᶠ i in l, (back e X i).IsIso := (shows _).isIso (e.app X).hom_isIso

theorem natural {X Y : A} (f : Mor X Y) :
    ∀ᶠ i in l, (unpack t).map (s.map f) i ≫ₐ back e Y i = back e X i ≫ₐ f :=
  Rep.eq ((shows (t.map _)).seq (shows _))
    ((shows _).seq (represents fun _ => f)) (e.natural f)

theorem mul (X Y : A) :
    ∀ᶠ i in l, (unpack t).mul _ _ i ≫ₐ
      (unpack t).map (s.mul X Y).hom i ≫ₐ back e _ i = back e X i ⊗ₐ back e Y i := by
  refine Rep.eq ((shows _).seq ((shows _).seq (shows _)))
    ((shows _).tensor (shows _)) ?_
  erw [← Mor.seq_assoc]
  exact (e.mul X Y).trans (Mor.seq_aid _)

theorem unit :
    ∀ᶠ i in l, (unpack t).unit i ≫ₐ
      (unpack t).map s.unit.hom i ≫ₐ back e _ i = aid _ := by
  refine Rep.eq ((shows _).seq ((shows _).seq (shows _))) (idRep _) ?_
  erw [← Mor.seq_assoc]
  exact e.unit

end Unback

end OAI.NumberTheory.Langlands.Stalks
