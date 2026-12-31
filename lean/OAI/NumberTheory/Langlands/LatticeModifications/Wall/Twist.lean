module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Adornment
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reed

/-!
# Twisting lugs over reeds

The Reed-generalization of Wall.Adornment `on`/`shift` methods.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {l : ℕ}
variable {r r' : Reed S}

namespace Reed

def focus (r : Reed S) (h : l ≤ r.level) : r.Y ⟶ S.atlas l :=
  r.base ≫ S.forget (by exact_mod_cast h)

lemma focus_equivariant (r : Reed S) (h : l ≤ r.level) :
    r.act.Equivariant (S.atlasAct l) (r.focus h) :=
  r.e.trans (S.equivariant_forget _)

@[reassoc] lemma Map.focus (f : r.Map r') (h : l ≤ r.level) (h' : l ≤ r'.level) :
    f.f ≫ r'.focus h' = r.focus h := by
  ext A x
  simp only [Reed.focus, comp_app, f.base]
  exact S.forget_forget ..

end Reed

namespace Lug

variable (Z : Lug S l)

def twist (r : Reed S) (h : l ≤ r.level) : Stage r.act :=
  Z.pull (r.focus_equivariant h)

section
variable (h : l ≤ r.level)

def twistMap : (Z.twist r h).space ⟶ Z.space :=
  Z.pullMap _

lemma twist_pullback :
    IsPullback (Z.twistMap h) (Z.twist r h).map Z.map (r.focus h) := pb.isPullback ..

lemma twist_equivariant :
    (Z.twist r h).act.Equivariant Z.act (Z.twistMap h) := Z.pull_equivariant _

lemma equivariant_twist {A : Space R.k} {a : A ⟶ S.inputs} {n : ℕ∞}
    {P : Reframe n a} {f : A ⟶ (Z.twist r h).space}
    (hz : P.Equivariant Z.act (f ≫ Z.twistMap h))
    (hr : P.Equivariant r.act (f ≫ (Z.twist r h).map)) :
    P.Equivariant (Z.twist r h).act f :=
  .of_two (Z.twist_pullback h) (Z.twist_equivariant h) (Z.twist r h).equivariant hz hr hr.le

end

structure Hom (W : Lug S l) where
  f : Z.space ⟶ W.space
  over : f ≫ W.map = Z.map
  eqv : Z.act.Equivariant W.act f

variable {W : Lug S l}

namespace Hom
variable {Z}
variable (k : Hom Z W) (r : Reed S) (h : l ≤ r.level)

def twist : (Z.twist r h).space ⟶ (W.twist r h).space :=
  pb.lift (Z.twistMap h ≫ k.f) (Z.twist r h).map (by
    rw [Category.assoc, k.over]; exact (Z.twist_pullback h).w)

@[reassoc] lemma twist_map : k.twist r h ≫ (W.twist r h).map = (Z.twist r h).map := rfl

lemma twist_pullback :
    IsPullback (k.twist r h) (Z.twistMap h) (W.twistMap h) k.f := by
  refine IsPullback.of_right ?_ rfl (W.twist_pullback h).flip
  rw [k.twist_map, k.over]
  exact (Z.twist_pullback h).flip

lemma twist_equivariant :
    (Z.twist r h).act.Equivariant (W.twist r h).act (k.twist r h) :=
  W.equivariant_twist h ((Z.twist_equivariant h).trans k.eqv) (Z.twist r h).equivariant

end Hom

variable (f : r.Map r') (h : l ≤ r.level) (h' : l ≤ r'.level)

def swivel : (Z.twist r h).space ⟶ (Z.twist r' h').space :=
  pb.lift (Z.twistMap h) ((Z.twist r h).map ≫ f.f) (by
    rw [Category.assoc, f.focus h]; exact (Z.twist_pullback h).w)

@[reassoc] lemma swivel_map :
    Z.swivel f h h' ≫ (Z.twist r' h').map = (Z.twist r h).map ≫ f.f := rfl

@[reassoc] lemma swivel_twistMap :
    Z.swivel f h h' ≫ Z.twistMap h' = Z.twistMap h := rfl

lemma swivel_pullback :
    IsPullback (Z.swivel f h h') (Z.twist r h).map (Z.twist r' h').map f.f := by
  refine IsPullback.of_right ?_ rfl (Z.twist_pullback h')
  rw [swivel_twistMap, f.focus h]
  exact Z.twist_pullback h

lemma swivel_equivariant :
    (Z.twist r h).act.Equivariant (Z.twist r' h').act (Z.swivel f h h') :=
  Z.equivariant_twist h' (Z.twist_equivariant h) ((Z.twist r h).equivariant.trans f.eqv)

lemma Hom.swivel {Z} (k : Hom Z W) :
    k.twist r h ≫ W.swivel f h h' = Z.swivel f h h' ≫ k.twist r' h' := rfl

end Lug

def Model.lug {T : Trait S} (M : Model (Layer.plain S l) T) : Lug S l :=
  ⟨M.special.space,M.special.base,M.special.input,M.special.act,M.special.equivariant_base⟩

namespace Drape

variable {T : Trait S} {M : Model (Layer.plain S l) T} (D : Drape M)

def stamp : EStamp M.lug.gd :=
  D.e.pull M.gdSp

def sHom : Lug.Hom D.S M.lug :=
  ⟨D.s,D.s_base,D.s_equivariant⟩

def qHom : Lug.Hom D.Q M.lug :=
  ⟨D.q,D.q_base,D.q_equivariant⟩

end Drape

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
