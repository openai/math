module

public import OAI.NumberTheory.Langlands.LatticeModifications.Raw
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Carrying arrows: graded monad identities and Kleisli composition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {X Y Y' Z Z' : N}

private theorem assoc_mid (X) (f : Mor Y Y') (Z) :
    (X ◁ₐ f) ▷ₐ Z ≫ₐ (tAssoc _ _ _).hom =
    (tAssoc _ _ _).hom ≫ₐ X ◁ₐ (f ▷ₐ Z) :=
  tAssoc_nat (aid X) f (aid Z)

private theorem assoc_right (X Y) (f : Mor Z Z') :
    (X ⊗ₒ Y) ◁ₐ f ≫ₐ (tAssoc _ _ _).hom =
    (tAssoc _ _ _).hom ≫ₐ X ◁ₐ (Y ◁ₐ f) := by
  simpa only [tMap_aid] using tAssoc_nat (aid X) (aid Y) f

private theorem triangle_right (X Y : N) :
    (tAssoc X Y (tUnit N)).hom ≫ₐ X ◁ₐ (tRUnit Y).hom = (tRUnit (X ⊗ₒ Y)).hom := by
  have t (Z : N) :
      ((tAssoc X Y (tUnit N)).hom ≫ₐ X ◁ₐ (tRUnit Y).hom) ▷ₐ Z ≫ₐ (tAssoc _ _ _).hom =
      (tRUnit (X ⊗ₒ Y)).hom ▷ₐ Z ≫ₐ (tAssoc _ _ _).hom := by
    rw [← tTriangle, Mor.seq_assoc, assoc_right, wr_seq, Mor.seq_assoc, assoc_mid, ← tTriangle,
      wl_seq, raₐ% tPentagon]
  have s := Mor.postcomp (t (tUnit N)) ((tAssoc _ _ _).inv ≫ₐ (tRUnit _).hom)
  simp only [Mor.seq_assoc, IsoA.hom_inv_seq, tRUnit_nat] at s
  simpa using congrArg ((tRUnit _).inv ≫ₐ ·) s

variable {G : Type} [AddCommGroup G] (R : Graded N G) {F : AF N C} (A : Active F)
variable {g h k m : G}

namespace Graded

theorem eta_hom (X : N) :
    (R.eta X).hom = (tRUnit X).inv ≫ₐ X ◁ₐ R.unit.hom := rfl

theorem join_left (X : N) (g : G) :
    (R.eta _).hom ≫ₐ R.join X (zero_add g) = aid _ := by
  rw [eta_hom, join, Mor.seq_assoc, raₐ% assoc_right, ← wl_seq, runit,
    triangle_right, IsoA.inv_hom]

theorem join_right (X : N) (g : G) :
    (R.eta X).hom ▷ₐ R.v g ≫ₐ R.join X (add_zero g) = aid _ := by
  rw [eta_hom, wr_seq, join, Mor.seq_assoc, raₐ% assoc_mid, ← wl_seq, lunit,
    tTriangle, ← wr_seq, IsoA.inv_hom, tMap_aid]

theorem join_assoc (X : N) {a b c : G}
    (e : a + b = g) (d : g + c = k) (e' : b + c = h) (d' : a + h = k) :
    R.join (X ⊗ₒ R.v c) e ≫ₐ R.join X d =
    R.join X e' ▷ₐ R.v a ≫ₐ R.join X d' := by
  simp only [join, wr_seq, Mor.seq_assoc]
  rw [raₐ% assoc_right, raₐ% assoc_mid, ← raₐ% tPentagon]
  simp only [← wl_seq]
  rw [← R.assoc ((add_comm _ _).trans e') ((add_comm _ _).trans d')]

theorem eta_nat (f : Mor (F X) (F Y)) :
    F.map (R.eta X).hom ≫ₐ A.wr f (R.v 0) = f ≫ₐ F.map (R.eta Y).hom := by
  simp only [eta_hom, AF.map_seq, Mor.seq_assoc]
  rw [← A.wr_natural]
  have u := Mor.postcomp (A.wr_unit f) (F.map (tRUnit _).inv)
  simp only [Mor.seq_assoc, ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.seq_aid] at u
  rw [raₐ% u, ← Mor.seq_assoc, ← AF.map_seq, IsoA.inv_hom, AF.map_aid, Mor.aid_seq]

theorem join_nat (e : g + h = k) (f : Mor (F X) (F Y)) :
    A.wr (A.wr f (R.v h)) (R.v g) ≫ₐ F.map (R.join Y e) =
    F.map (R.join X e) ≫ₐ A.wr f (R.v k) := by
  simp only [join, AF.map_seq, Mor.seq_assoc]
  rw [raₐ% A.wr_assoc, A.wr_natural]

end Graded

namespace Car

variable {R A}

theorem ext {f f' : Car R A g X Y} (h : f.arr = f'.arr) : f = f' := h

@[simp] theorem arr_mk (f : Mor (F X) (F (Y ⊗ₒ R.v g))) :
    (mk f : Car R A g X Y).arr = f := rfl

@[simp] theorem mk_arr (f : Car R A g X Y) : mk f.arr = f := rfl

@[simp] theorem arr_zero : (0 : Car R A g X Y).arr = 0 := rfl

theorem arr_add (f f' : Car R A g X Y) : (f + f').arr = f.arr + f'.arr := rfl

@[simp] theorem regrade_rfl (f : Car R A g X Y) : f.regrade rfl = f := rfl

@[simp] theorem regrade_regrade (f : Car R A g X Y) (e : g = h) (d : h = k) :
    (f.regrade e).regrade d = f.regrade (e.trans d) := by
  subst h
  rfl

@[simp] theorem regrade_zero (e : g = h) : (0 : Car R A g X Y).regrade e = 0 := by
  subst h
  rfl

theorem regrade_add (f f' : Car R A g X Y) (e : g = h) :
    (f + f').regrade e = f.regrade e + f'.regrade e := by
  subst h
  rfl

variable (R A)

theorem arr_pure (f : Mor (F X) (F Y)) :
    (pure R A f).arr = f ≫ₐ F.map (R.eta Y).hom := rfl

@[simp] theorem pure_zero : pure R A (0 : Mor (F X) (F Y)) = 0 := by
  apply ext
  rw [arr_pure, Mor.zero_seq, arr_zero]

theorem pure_add (f f' : Mor (F X) (F Y)) :
    pure R A (f + f') = pure R A f + pure R A f' := by
  apply ext
  simp only [arr_add, arr_pure, Mor.add_seq]

@[simp] theorem act_pure (f : Mor (F X) (F Y)) (g : G) :
    (pure R A f).act (add_zero g) = A.wr f (R.v g) := by
  rw [act, arr_pure, A.wr_seq, Mor.seq_assoc, A.wr_passive, ← AF.map_seq,
    R.join_right, AF.map_aid, Mor.seq_aid]

@[simp] theorem act_id (X : N) (g : G) :
    (pure R A (aid (F X))).act (add_zero g) = aid _ := by
  rw [act_pure, ← F.map_aid X, A.wr_passive, tMap_aid, AF.map_aid]

variable {R A}

@[simp] theorem eta_act (f : Car R A g X Y) :
    F.map (R.eta X).hom ≫ₐ f.act (zero_add g) = f.arr := by
  rw [act, raₐ% R.eta_nat, ← AF.map_seq, R.join_left, AF.map_aid, Mor.seq_aid]

@[simp] theorem act_regrade (f : Car R A g X Y) (e : g = h) (d : m + h = k) :
    (f.regrade e).act d = f.act (by rw [e, d]) := by
  subst h
  rfl

theorem act_add (f f' : Car R A h X Y) (e : g + h = k) :
    (f + f').act e = f.act e + f'.act e := by
  simp only [act, arr_add, A.wr_add, Mor.add_seq]

@[simp] theorem act_zero (e : g + h = k) : (0 : Car R A h X Y).act e = 0 :=
  add_left_cancel ((act_add 0 0 e).symm.trans (by simp))

theorem arr_thenTo (f : Car R A g X Y) (f' : Car R A h Y Z) (e : g + h = k) :
    (f.thenTo f' e).arr = f.arr ≫ₐ f'.act e := rfl

theorem regrade_thenTo (f : Car R A g X Y) (e : g = k) (f' : Car R A h Y Z) (d : k + h = m) :
    (f.regrade e).thenTo f' d = f.thenTo f' (by rw [e, d]) := by
  subst k
  rfl

theorem thenTo_regrade (f : Car R A g X Y) (f' : Car R A h Y Z) (e : h = k) (d : g + k = m) :
    f.thenTo (f'.regrade e) d = f.thenTo f' (by rw [e, d]) := by
  subst k
  rfl

theorem thenTo_change (f : Car R A g X Y) (f' : Car R A h Y Z) (e : g + h = k) (d : k = m) :
    (f.thenTo f' e).regrade d = f.thenTo f' (e.trans d) := by
  subst m
  rfl

@[simp] theorem id_thenTo (f : Car R A g X Y) :
    (pure R A (aid (F X))).thenTo f (zero_add g) = f := by
  apply ext
  rw [arr_thenTo, arr_pure, Mor.aid_seq, eta_act]

@[simp] theorem thenTo_id (f : Car R A g X Y) :
    f.thenTo (pure R A (aid (F Y))) (add_zero g) = f := by
  apply ext
  rw [arr_thenTo, act_id, Mor.seq_aid]

theorem thenTo_pure (R : Graded N G) (A : Active F)
    (f : Mor (F X) (F Y)) (f' : Mor (F Y) (F Z)) :
    (pure R A f).thenTo (pure R A f') (add_zero 0) = pure R A (f ≫ₐ f') := by
  apply ext
  rw [arr_thenTo, arr_pure, Mor.seq_assoc, eta_act, arr_pure, arr_pure, Mor.seq_assoc]

theorem add_thenTo (f f' : Car R A g X Y) (j : Car R A h Y Z) (e : g + h = k) :
    (f + f').thenTo j e = f.thenTo j e + f'.thenTo j e := by
  apply ext
  simp only [arr_add, arr_thenTo, Mor.add_seq]

theorem thenTo_add (f : Car R A g X Y) (j j' : Car R A h Y Z) (e : g + h = k) :
    f.thenTo (j + j') e = f.thenTo j e + f.thenTo j' e := by
  apply ext
  simp only [arr_add, arr_thenTo, act_add, Mor.seq_add]

theorem act_thenTo {a b c : G} (f : Car R A b X Y) (j : Car R A c Y Z)
    (e : a + b = g) (d : g + c = k) (e' : b + c = h) (d' : a + h = k) :
    (f.thenTo j e').act d' = f.act e ≫ₐ j.act d := by
  simp only [act, arr_thenTo, A.wr_seq, A.wr_passive, Mor.seq_assoc]
  rw [← raₐ% R.join_nat]
  simp only [← AF.map_seq]
  rw [R.join_assoc _ e d e' d']

theorem thenTo_assoc {a b c : G} {W : N} (f : Car R A a X Y) (j : Car R A b Y Z)
    (l : Car R A c Z W) (e : a + b = g) (d : g + c = k) (e' : b + c = h) (d' : a + h = k) :
    (f.thenTo j e).thenTo l d = f.thenTo (j.thenTo l e') d' := by
  apply ext
  simp only [arr_thenTo, Mor.seq_assoc]
  rw [act_thenTo _ _ e d e' d']

end Car

namespace Ent

variable {R A} {x y z w : Atom N G}

@[simp] theorem id_seq (f : Ent R A x y) :
    (id R A x).seq f = f := by
  rw [seq, id, ofEq, Car.regrade_thenTo, Car.id_thenTo]

@[simp] theorem seq_id (f : Ent R A x y) :
    f.seq (id R A y) = f := by
  rw [seq, id, ofEq, Car.thenTo_regrade, Car.thenTo_id]

@[simp] theorem seq_assoc (f : Ent R A x y) (g : Ent R A y z) (h : Ent R A z w) :
    (f.seq g).seq h = f.seq (g.seq h) := by
  unfold seq
  apply Car.thenTo_assoc

theorem add_seq (f f' : Ent R A x y) (g : Ent R A y z) :
    seq (f + f') g = f.seq g + f'.seq g :=
  Car.add_thenTo f f' g _

theorem seq_add (f : Ent R A x y) (g g' : Ent R A y z) :
    f.seq (g + g') = f.seq g + f.seq g' :=
  Car.thenTo_add f g g' _

@[simp] theorem zero_seq (x) (g : Ent R A y z) :
    (0 : Ent R A x y).seq g = 0 :=
  add_left_cancel ((add_seq 0 0 g).symm.trans (by simp))

@[simp] theorem seq_zero (f : Ent R A x y) (z) :
    f.seq (0 : Ent R A y z) = 0 :=
  add_left_cancel ((seq_add f 0 0).symm.trans (by simp))

@[simp] theorem eval_zero :
    (0 : Ent R A x y).eval = 0 := Car.act_zero _

theorem eval_add (f f' : Ent R A x y) :
    eval (f + f') = f.eval + f'.eval := Car.act_add f f' _

@[simp] theorem eval_seq (f : Ent R A x y) (g : Ent R A y z) :
    (f.seq g).eval = f.eval ≫ₐ g.eval := by
  unfold seq eval
  apply Car.act_thenTo

variable (R A)

@[simp] theorem eval_id (x : Atom N G) :
    (id R A x).eval = aid _ := by
  rw [id, ofEq, eval, Car.act_regrade, Car.act_id]
  rfl

theorem ofEq_seq (e : x.g = y.g) (d : y.g = z.g)
    (f : Mor (F x.aux) (F y.aux)) (g : Mor (F y.aux) (F z.aux)) :
    (ofEq R A e f).seq (ofEq R A d g) = ofEq R A (e.trans d) (f ≫ₐ g) := by
  rw [seq, ofEq, ofEq, ofEq, Car.regrade_thenTo, Car.thenTo_regrade,
    ← Car.thenTo_pure, Car.thenTo_change]

end Ent

end OAI.NumberTheory.Langlands.LatticeModifications
