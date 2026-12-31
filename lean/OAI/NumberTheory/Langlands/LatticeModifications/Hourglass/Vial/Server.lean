module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum.Dial
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.AcReassociation

/-! Entry action obtained by feeding an active arrow to a multiplication. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Vial

open scoped Ac
set_option autoImplicit false

open Pendulum Supply

variable {N C : Ac.{0}} [Tensor N] {F : AF N C} (A : Active F)
variable {X Y R P Q P' Q' D E U : N}

private def tail (Y : N) (m : Mor (R ⊗ₒ P) Q) :=
  (tAssoc ..).hom ≫ₐ Y ◁ₐ m

public def serve (f : Mor (F X) (F (Y ⊗ₒ R))) (m : Mor (R ⊗ₒ P) Q) :
    Mor (F (X ⊗ₒ P)) (F (Y ⊗ₒ Q)) :=
  A.wr f P ≫ₐ F.map (tail Y m)

private theorem wr_append (f : Mor (F X) (F Y)) (p : Mor (P ⊗ₒ D) (P' ⊗ₒ E)) :
    A.wr (A.wr f P) D ≫ₐ F.map (append Y p) =
      F.map (append X p) ≫ₐ A.wr (A.wr f P') E := by
  have e := Mor.postcomp (A.wr_assoc f P' E) (F.map (tAssoc ..).inv)
  simp only [Mor.seq_assoc, ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.seq_aid] at e
  simp only [append, AF.map_seq, Mor.seq_assoc]
  rw [raₐ% A.wr_assoc, raₐ% A.wr_natural, e]
  rw [← Mor.seq_assoc (F.map (tAssoc ..).inv), ← AF.map_seq, IsoA.inv_hom,
    AF.map_aid, Mor.aid_seq]

public theorem across
    (f : Mor (F X) (F (Y ⊗ₒ R)))
    {m : Mor (R ⊗ₒ P) Q} {m' : Mor (R ⊗ₒ P') Q'}
    {p : Mor (P ⊗ₒ U) P'} {q : Mor (Q ⊗ₒ U) Q'}
    (h : m ▷ₐ U ≫ₐ q = (tAssoc ..).hom ≫ₐ R ◁ₐ p ≫ₐ m')
    (g : Mor D (U ⊗ₒ E)) :
    A.wr (serve A f m) D ≫ₐ F.map (append Y (Insert.one q g)) =
      F.map (append X (Insert.one p g)) ≫ₐ A.wr (serve A f m') E := by
  have w : tail Y m ▷ₐ D ≫ₐ append Y (Insert.one q g) =
      append (Y ⊗ₒ R) (Insert.one p g) ≫ₐ tail Y m' ▷ₐ E := by
    unfold tail append Insert.one
    calc
      _ = (tAssoc ..).hom ▷ₐ D ≫ₐ append Y (Insert.one (m ▷ₐ U ≫ₐ q) g) := by
        unfold append Insert.one
        strings
      _ = _ := by
        rw [h]
        unfold append Insert.one
        strings
  simp only [serve, Active.wr_seq, Active.wr_passive, Mor.seq_assoc, ← AF.map_seq]
  rw [w, AF.map_seq, raₐ% wr_append]

public def bend (Z X : N) {P P' : N} (e : P = P') :
    IsoA (F ((Z ⊗ₒ X) ⊗ₒ P)) (F (Z ⊗ₒ (X ⊗ₒ P'))) :=
  e ▸ F.iso (tAssoc ..)

private theorem slide
    (Z : N) (f : Mor (F X) (F (Y ⊗ₒ R)))
    (e : P = P') (d : Q = Q')
    {m : Mor (R ⊗ₒ P) Q} {m' : Mor (R ⊗ₒ P') Q'} (h : ArrowEq m m') :
    serve A (A.wl Z f ≫ₐ F.map (tAssoc ..).inv) m ≫ₐ (bend Z Y d).hom =
      (bend Z X e).hom ≫ₐ A.wl Z (serve A f m') := by
  cases e; cases d; cases h.eq
  have u (X P : N) : (bend (F := F) Z X (rfl : P = P)).hom = F.map (tAssoc ..).hom := rfl
  simp only [u, serve, Active.wr_seq, Active.wr_passive, Active.wl_seq,
    Active.wl_passive, Mor.seq_assoc, ← AF.map_seq]
  have w : (tAssoc Z Y R).inv ▷ₐ P ≫ₐ tail (Z ⊗ₒ Y) m ≫ₐ (tAssoc ..).hom =
      (tAssoc ..).hom ≫ₐ Z ◁ₐ tail Y m := by unfold tail; strings
  rw [w, AF.map_seq, raₐ% A.w_assoc]

public theorem shifted {G : Type} [AddCommGroup G] {R : Graded N G} {x y : Atom N G}
    (z : Atom N G) (f : Ent R A x y)
    (e : R.v (z.g + x.g) = P) (d : R.v (z.g + y.g) = Q)
    (r : (y.g - x.g) + (z.g + x.g) = z.g + y.g)
    {m : Mor (R.v (y.g - x.g) ⊗ₒ P) Q} (h : ArrowEq (R.mul r) m) :
    Ent.eval (Ent.wl z f) ≫ₐ (bend z.aux y.aux d).hom =
      (bend z.aux x.aux e).hom ≫ₐ A.wl z.aux (serve A f.arr m) := by
  rw [Ent.eval, Ent.wl, Car.act_regrade]
  exact slide A _ f.arr e d h

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Vial
