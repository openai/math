module

public import OAI.NumberTheory.Langlands.LatticeModifications.Benz
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! # Sowing commutes with fresh arrows -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

section

variable {N C : Ac.{0}} [Tensor N] {F : AF N C} {A : Active F}
  {G : Type} [AddCommGroup G] {R : Graded N G} {g h k : G} {X Y : N}

private theorem ru (f : Mor (F X) (F Y)) :
    F.map (tRUnit X).inv ≫ₐ A.wr f (tUnit _) = f ≫ₐ F.map (tRUnit Y).inv := by
  apply (F.map_isIso (tRUnit Y).hom_isIso).cancel_right.mp
  rw [Mor.seq_assoc, A.wr_unit, ← raₐ% F.map_seq, Mor.seq_assoc, ← F.map_seq]
  simp

private def spin (A : Active F) (v : Mor (F (tUnit _)) (F (R.v h))) (X) : Car R A h X X :=
  Car.mk (F.map (tRUnit X).inv ≫ₐ A.wl X v)

private theorem swivel (f : Car R A g X Y) (v : Mor (F (tUnit _)) (F (R.v h)))
    (c : A.Commute f.arr v) (e : g+h = k) (d : h+g = k) :
    f.thenTo (spin A v Y) e = (spin A v X).thenTo f d := by
  have l :
      ((tRUnit Y).inv ▷ₐ R.v g) ≫ₐ (tAssoc ..).hom =
        Y ◁ₐ (tLUnit (R.v g)).inv := by strings
  have b :
      (tLUnit (R.v g)).inv ≫ₐ (tBraid ..).hom =
        (tRUnit _).inv := by strings
  have r : (tRUnit (Y ⊗ₒ R.v g)).inv ≫ₐ (tAssoc ..).hom =
      Y ◁ₐ (tRUnit _).inv := by strings
  unfold Active.Commute at c
  unfold spin Car.thenTo Car.act Graded.join
  simp only [Car.arr_mk, A.wr_seq, A.wr_passive, F.map_seq, Mor.seq_assoc]
  rw [← raₐ% c, raₐ% ru,
    raₐ% A.w_assoc, raₐ% A.wl_assoc, ← raₐ% F.map_seq, l]

  rw [← raₐ% F.map_seq, r]
  simp only [← A.wl_passive, ← A.wl_seq]
  rw [R.braid d e, F.map_seq, raₐ% A.wr_braid, ← raₐ% F.map_seq, b]

end

open Supply Aglet

variable {I : Type} {M : Machine I} {U : UFrame I} {x y : Aglet I}
  {a b : Grain M.N}

theorem Shoot.sow_square (f : Shoot M a b) (v : Coins M (y+x).w)
    (c : ∀ᶠ i in U.f, (M.bench i).A.Commute (f.val i).arr (v i))
    (d : Free U x y) (h : Free U a.ag (y+x)) (j : Free U b.ag (y+x)) :
    (f.seq (sow v b (b.ag+x+y))).Same U
      ((sow v a (a.ag+x+y)).seq ((f.plus x).plus y)) := by
  filter_upwards [c,h,j,h.symm.right.symm,j.symm.right.symm,
    h.symm.left.symm.add d,j.symm.left.symm.add d]
    with i m p q s t k l
  have grade (z : Aglet I) (dz : Disjoint (z.w i) ((y+x).w i)) :
      (y+x).grade i = (z+x+y).grade i - z.grade i := by
    rw [add_assoc, add_comm x y, grade_add _ dz, add_sub_cancel_left]
  change (f.val i).seq ((sow v b (b.ag+x+y)).val i) =
    ((sow v a (a.ag+x+y)).val i).seq (((f.plus x).plus y).val i)
  unfold Ent.seq
  erw [plus_val (f.plus x) _ k l, plus_val f _ s t, Car.regrade_regrade,
    sow_val v _ (grade _ p), sow_val v _ (grade _ q),
    Car.regrade_thenTo, Car.thenTo_regrade, Car.thenTo_regrade]
  exact swivel (f.val i) (v i) m _ _


namespace Aglet.Free

variable {z : Aglet I}

theorem fst (h : Free U x (y+z)) : Free U x y := h.symm.left.symm
theorem snd (h : Free U x (y+z)) : Free U x z := h.symm.right.symm

end Aglet.Free

namespace Turnip

variable {T : Turnip M} {H : Hedge M} {G : Guard M} {peel : Prop} {p : Petition M}

theorem Asks.width_c (h : T.Asks H peel p) : p.a.width ≤ p.c.width := by
  have eq : p.c.width = p.b.width := by
    rcases h.d with ⟨-,j⟩|⟨-,j⟩
    · exact (show ∀ {c b} (d : Shoot M c b), Identity d → c.width = b.width from by
        rintro _ _ _ ⟨⟩; rfl) _ j
    · exact j.width
  rw [eq]
  exact h.a.width.le_of_le h.b.width h.f.width

theorem widened (k : G.Narrower H.guard H.st.U)
    {Y} {v : Coins M Y} (h : permitsSow H.st.U G v) :
    permitsSow H.st.U H.guard v := by
  filter_upwards [k.accepts, h] with i s t using fun E => s _ (t E)

/-- Actually pays in horizontal arrows after shift twice. -/
theorem Strong.deliver (S : T.Strong H G peel) (k : G.Narrower H.guard H.st.U)
    (asks : T.Asks H peel p) (rx : H.Ready x) (wx : x.width = -p.a.width)
    (d : Free H.st.U x y)
    (ha : Free H.st.U p.a (y+x)) (hb : Free H.st.U p.b.ag (y+x))
    (hc : Free H.st.U p.c.ag (y+x))
    (paid : T.Paid H G p x) :
    ∃ (v : H.Arrow (Grain.plus 1 y) (((p.a.root M).plus x).plus y))
      (u : H.Arrow (Grain.plus 1 y) ((p.c.plus x).plus y)),
      T.Sown H v.shoot ∧ permits H.st.U G v.shoot ∧ permits H.st.U G u.shoot ∧
      T.agrees
        (v.shoot.seq ((p.f.plus x).plus y))
        (u.shoot.seq ((p.d.plus x).plus y)) := by
  obtain ⟨v,gr,supp,pv,u,pu,su,eq⟩ := paid
  have n : T.Nice H (p.a+x) v :=
    ⟨asks.a.add rx ha.snd, by rw [add_width,wx,add_neg_cancel],
      gr,supp,widened k pv⟩
  have one (z) : Free H.st.U (1 : Grain M.N).ag z := Free.zero ..
  have e : p.a+x = (1 : Grain M.N).ag+(p.a+x) := (zero_add _).symm
  have lu : H.Legal u := by
    refine ⟨?_,su,?_⟩
    · filter_upwards [(asks.c.ready.add rx hc.snd).width.le] with i wi
      change (0 : Aglet I).year i ≤ _
      have zero : (0 : Aglet I).year i = 0 := Tokens.width_empty
      rw [zero]
      refine le_trans ?_ wi
      rw [add_width,wx, ← sub_eq_add_neg]
      exact sub_nonneg.mpr asks.width_c
    · filter_upwards [k.accepts,pu] with i h j using h _ j
  have da := ha.fst.add d
  have db := hb.fst.add d
  have dc := hc.fst.add d
  exact
    ⟨⟨_, (n.legal e (one _)).plus (one _) da⟩, ⟨_, lu.plus (one _) dc⟩,
      (n.sown e (one _)).plus da, (pv.sow e (one _)).plus (one _) da,
      pu.plus (one _) dc,
      S.same (S.repot eq _ db)
        (Shoot.plus_seq _ _ (one _) da db)
        (Shoot.plus_seq _ _ (one _) dc db)⟩

end Turnip

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
