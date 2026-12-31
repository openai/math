module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedMover
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedCovers
public import OAI.CategoryTheory.Langlands.SwapRight
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.STFun.CoversSwap

/-!
# Based coefficients

Realizing the wire module with a coefficient via a based tensor functor.
The comparison commutes with swapping out a spectator.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

open ArithmeticIntersections Arith

variable {R S T : Arith} {W : Ac} [Tensor W]

namespace TFun

open CategoryTheory.Langlands

variable (F : TFun W R.B)

/-- Values on wires with a coefficient. -/
abbrev coeff (D : R.Bundle) : AF W R.B :=
  F.toAF.seq (tRight (D : R.B))

def pass (D : R.Bundle) (X Y : W) :
    Mor (R.obj (F (X ⊗ₒ Y)) ⊗ₒ D.obj) ((R.obj (F X) ⊗ₒ D.obj) ⊗ₒ R.obj (F Y)) :=
  R.obj.map (F.mul X Y).inv ▷ₐ _ ≫ₐ (tSwapRight ..).hom

end TFun

namespace ArithmeticIntersections.Arith.BasedTMap

variable {F : TFun W R.B} {G : TFun W S.B}
variable (m : BasedTMap F G) (D : R.Bundle) (E : S.Bundle) (e : IsoA (m.c D.obj) E.obj)

/-- Insert a coefficient (with its identification) to get a based additive map. -/
@[instance_reducible]
def coeff : BasedAddMap (F.coeff D) (G.coeff E) :=
  m.toAddMap.basedC
    { app X := (m.cT.pairCmp_isIso (m.ciso X).hom_isIso e.hom_isIso).iso
      natural f := (m.cT.covers_tensor (m.covers_wire f) (.refl e.hom_isIso)).eq }

lemma mover_post (Y : W) {X : R.C} {x : S.C} (i : Mor (m.c X) x) :
    m.mover.app X Y ≫ₐ i ▷ₐ S.obj (G Y) =
      m.cT.pairCmp i (m.ciso Y).hom := by
  simp only [mover, STFun.pairCmp]
  rw [Mor.seq_assoc, tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid]
  rfl

lemma coeff_pass (X Y : W) :
    m.c.map (F.pass D X Y) ≫ₐ m.mover.app _ Y ≫ₐ
        ((m.coeff D E e).ciso X).hom ▷ₐ S.obj (G Y) =
      ((m.coeff D E e).ciso (X ⊗ₒ Y)).hom ≫ₐ G.pass E X Y := by
  rw [m.mover_post]
  exact ((m.cT.covers_tensor (m.covers_mul_inv X Y) (.refl e.hom_isIso)).seq
    (m.cT.covers_swapRight (m.ciso X).hom_isIso (m.ciso Y).hom_isIso e.hom_isIso)).eq

lemma coeff_trans_cut (Z : S.Bundle) (a : IsoA E.obj Z.obj) {X : W} (p) :
    (m.coeff D Z (e.trans a)).cut (X := X) p =
      ((G.bundle X).gen ◁ₐ E.map Z a.hom).push ((m.coeff D E e).cut (X := X) p) := by
  have he : ((m.coeff D Z (e.trans a)).ciso X).hom =
      ((m.coeff D E e).ciso X).hom ≫ₐ (G.bundle X).obj ◁ₐ a.hom := by
    change m.cT.pairCmp (m.ciso X).hom (e.hom ≫ₐ a.hom) =
      m.cT.pairCmp (m.ciso X).hom e.hom ≫ₐ _
    erw [STFun.pairCmp, STFun.pairCmp, Mor.seq_assoc, tMap_seq_tMap, Mor.seq_aid]
  rw [BasedAddMap.cut, BasedAddMap.cut, BasedAddMap.giso_hom, BasedAddMap.giso_hom, he]
  erw [Bundle.map_seq _ ((G.bundle X).tensor E) ((G.bundle X).tensor Z),
    Bundle.map_tensor, Bundle.map_aid, Mor.seq_push]
  rfl

end ArithmeticIntersections.Arith.BasedTMap

namespace ArithmeticIntersections.Arith.BasedAddMap

variable {F : TFun W R.B} {G : TFun W S.B} {H : TFun W T.B}
variable {D : S.Bundle} {m : BasedAddMap F.toAF (G.coeff D)}
variable {u : m.toAddMap.Mover F G}

def Plays (m : BasedAddMap F.toAF (G.coeff D)) (u : m.toAddMap.Mover F G) : Prop :=
  ∀ X Y : W, u.app (R.obj (F X)) Y ≫ₐ (m.ciso X).hom ▷ₐ S.obj (G Y) =
    m.c.map (R.obj.map (F.mul X Y).hom) ≫ₐ
      (m.ciso (X ⊗ₒ Y)).hom ≫ₐ G.pass D X Y

lemma Plays.seq (h : m.Plays u) (n : BasedTMap G H)
    (E : T.Bundle) (e : IsoA (n.c D.obj) E.obj) :
    (m.seq (n.coeff D E e)).Plays (u.seq n.mover) := by
  intro X Y
  let i X := (m.ciso X).hom
  let j X := ((n.coeff D E e).ciso X).hom
  let mul := R.obj.map (F.mul X Y).hom
  change (n.c.map (u.app _ Y) ≫ₐ n.mover.app _ Y) ≫ₐ
    (n.c.map (i X) ≫ₐ j X) ▷ₐ _ =
    n.c.map (m.c.map mul) ≫ₐ
      (n.c.map (i (X ⊗ₒ Y)) ≫ₐ j (X ⊗ₒ Y)) ≫ₐ H.pass E X Y
  rw [wr_seq, Mor.seq_assoc, ← raₐ% n.valid_mover.natural_right,
    ← raₐ% n.c.map_seq]
  erw [h X Y]
  simp only [AF.map_seq, Mor.seq_assoc]
  erw [n.coeff_pass D E e X Y]

end ArithmeticIntersections.Arith.BasedAddMap

end OAI.NumberTheory.Langlands
