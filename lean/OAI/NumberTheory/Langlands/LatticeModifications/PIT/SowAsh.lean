module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Petition
public import OAI.NumberTheory.Langlands.LatticeModifications.Benz
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! # Seed insertion wires -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

private theorem seed_wire {N C : Ac} [Tensor N] {F : AF N C} (A : Active F)
    (E : N) {Y} (g : Mor (F (tUnit _)) (F Y)) {X Z} (f : Mor (X ⊗ₒ Y) Z) :
    A.wr (F.map (tRUnit E).inv ≫ₐ A.wl E g) X ≫ₐ
      F.map ((tAssoc E Y X).hom ≫ₐ E ◁ₐ ((tBraid Y X).hom ≫ₐ f)) =
    A.wl E (F.map (tRUnit X).inv ≫ₐ A.wl X g ≫ₐ F.map f) := by
  have m :
      ((tRUnit E).inv ▷ₐ X) ≫ₐ (tAssoc ..).hom =
        E ◁ₐ (tLUnit X).inv := by strings
  have b :
      (tLUnit X).inv ≫ₐ (tBraid ..).hom = (tRUnit X).inv := by strings
  rw [A.wr_seq, A.wr_passive, F.map_seq, Mor.seq_assoc, raₐ% A.w_assoc,
    ← raₐ% F.map_seq, m, ← A.wl_passive,
    ← A.wl_passive, ← A.wl_seq, ← A.wl_seq, F.map_seq,
    raₐ% A.wr_braid, ← raₐ% F.map_seq, b]


variable {I : Type} {M : Machine I}

private theorem join_eq (M : Machine I) (i : I) (X Y Z : Tokens)
    (e : deg X + deg Y = deg Z) (E : M.N i) :
    (M.R i).join E e =
      (tAssoc ..).hom ≫ₐ E ◁ₐ ((tBraid ..).hom ≫ₐ (M.book i).mul X Y Z) := by
  classical
  have q : (M.book i).mul X Y Z = (M.R i).mul e := dite_eq_left e
  unfold Graded.join
  rw [q, (M.R i).braid _ e]
  rfl

theorem ash_sow {a : Grain M.N} {b x : Aglet I} (g : Coins M x.w) (i : I)
    (e : deg (a.w i) + deg (x.w i) = deg (b.w i)) :
    (sow g a b).ash i =
      (M.bench i).A.wl (a.aux i) (put M i (a.w i) (x.w i) (b.w i) (g i)) := by
  have d : x.grade i = b.grade i - a.ag.grade i := eq_sub_of_add_eq' e
  unfold Shoot.ash Ent.eval
  erw [sow_val g _ d, Car.act_regrade]
  unfold Car.act
  erw [join_eq M i _ _ _ e]
  exact seed_wire _ _ _ _


theorem Shoot.supports_ash {a b : Grain M.N} (f : Shoot M a b) (i : I)
    {r} (s : (M.bench i).s.Supports r (f.val i).arr) :
    (M.bench i).s.Supports r (f.ash i) :=
  (s.wr _).seq ((M.bench i).s.supports_passive ..)

theorem Shoot.ash_id (a : Grain M.N) (i) : (Shoot.id M a).ash i = aid _ :=
  Ent.eval_id ..

namespace Turnip

theorem cash_same {U : UFrame I} {a b : Grain M.N} {f g f' g' : Shoot M a b}
    {r : ActiveTest M}
    (h : Residue r U f g) (u : f.Same U f') (v : g.Same U g') :
    Residue r U f' g' := by
  filter_upwards [h,u,v] with i h j k
  rwa [← j, ← k]

private theorem regrades {r : ActiveTest M} {i : I} {d e X Y}
    {f g : Car (M.R i) (M.bench i).A d X Y}
    (h : r i (f.arr - g.arr)) (l : d = e) :
    r i ((f.regrade l).arr - (g.regrade l).arr) := by subst e; exact h

theorem cash_repot {U : UFrame I} {a b : Grain M.N} {f g : Shoot M a b}
    {r : ActiveTest M} (s : Residue r U f g) (x : Aglet I)
    (h : Aglet.Free U a.ag x) (j : Aglet.Free U b.ag x) :
    Residue r U (f.plus x) (g.plus x) := by
  filter_upwards [s,h,j] with i s u v
  rw [Shoot.plus_val _ _ u v, Shoot.plus_val _ _ u v]
  exact regrades s _

end Turnip
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
