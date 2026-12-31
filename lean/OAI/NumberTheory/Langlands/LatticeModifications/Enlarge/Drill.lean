module

import OAI.NumberTheory.Langlands.Active.ActiveMore
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Tube
public import OAI.NumberTheory.Langlands.LatticeModifications.Eval
public import OAI.NumberTheory.Langlands.LatticeModifications.Whisk

/-!
# Drilling with larger matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open PIT
open scoped Ac

section integral
variable {B : Bench} {R : Graded B.N Grade} {l : Lamp B} (e : Boost l)
variable {p q r : Pkt B.N Grade} {X Y : B.N} {g h : Grade}

def drillCar (f : Car R B.A g X Y) : Car R e.active g X Y :=
  .mk (e.map f.arr)

def drill (f : Mat R B.A p q) : Mat R e.active p q :=
  fun i j => drillCar e (f.at i j)

theorem drillCar_arr (f : Car R B.A g X Y) : (drillCar e f).arr = e.map f.arr := rfl

theorem drillCar_zero : drillCar e (0 : Car R B.A g X Y) = 0 := by
  apply Car.ext
  simp [drillCar_arr]

theorem drillCar_regrade (f : Car R B.A g X Y) (a : g = h) :
    drillCar e (f.regrade a) = (drillCar e f).regrade a := by subst h; rfl

theorem drillCar_whiskL (Z : B.N) (f : Car R B.A g X Y) :
    drillCar e (f.whiskL Z) = (drillCar e f).whiskL Z := by
  apply Car.ext
  simp [Car.whiskL, drillCar_arr]

theorem drillCar_whiskR (f : Car R B.A g X Y) (Z : B.N) :
    drillCar e (f.whiskR Z) = (drillCar e f).whiskR Z := by
  apply Car.ext
  simp [Car.whiskR, Car.whiskL, drillCar_arr]

theorem drill_at (f : Mat R B.A p q) (i j) :
    (drill e f).at i j = drillCar e (f.at i j) := rfl

theorem drill_wl (r : Pkt B.N Grade) (f : Mat R B.A p q) :
    drill e (f.wl r) = (drill e f).wl r := by
  apply Mat.ext
  rintro ⟨i, j⟩ ⟨k, l⟩
  by_cases h : i = k
  · subst k
    rw [drill_at, Mat.wl_same, Mat.wl_same, drill_at]
    unfold Ent.wl
    rw [drillCar_regrade, drillCar_whiskL]
  · rw [drill_at, Mat.wl_ne _ _ _ _ h, Mat.wl_ne _ _ _ _ h, drillCar_zero]

theorem drill_wr (f : Mat R B.A p q) (r : Pkt B.N Grade) :
    drill e (f.wr r) = (drill e f).wr r := by
  apply Mat.ext
  rintro ⟨i, j⟩ ⟨k, l⟩
  by_cases h : j = l
  · subst l
    rw [drill_at, Mat.wr_same, Mat.wr_same, drill_at]
    unfold Ent.wr
    rw [drillCar_regrade, drillCar_whiskR]
  · rw [drill_at, Mat.wr_ne _ _ _ _ h, Mat.wr_ne _ _ _ _ h, drillCar_zero]

theorem drill_eval (f : Mat R B.A p q) :
    e.map f.eval = (drill e f).eval := by
  symm; apply Mat.eval_ext
  intro i j
  change e.eval.map _ ≫ₐ _ ≫ₐ e.eval.map _ = _
  rw [← e.map_passive, ← e.map_passive, ← e.map_seq, ← e.map_seq,
    Mat.eval_cell, drill_at]
  simp [Ent.eval, Car.act, drillCar_arr]

theorem comm_regrade {V W : B.N} {u : Mor (e.eval V) (e.eval W)} (f : Car R e.active g X Y)
    (hf : e.active.Commute f.arr u) (t : g = h) :
    e.active.Commute (f.regrade t).arr u := by subst h; exact hf

theorem commute_wl {s} {f : Mat R e.active p q} {g : Mat R e.active r s}
    (h : f.Commute g) (t) :
    (f.wl t).Commute g := by
  rintro ⟨i, j⟩ ⟨k, m⟩ a b
  by_cases hh : i = k
  · subst k
    rw [Mat.wl_same]
    exact comm_regrade e _
      (((h j m a b).wl_left _).seq_left (Active.Commute.passive_left ..)) _
  · rw [Mat.wl_ne _ _ _ _ hh]
    exact Active.Commute.zero_left ..

end integral

variable {I : Type} {M : Machine I} {i : I} {l : Lamp (M.bench i)} (e : Boost l)
variable {p q r s : Pkt (M.N i) Grade}

theorem tube_seq (f : Mat (M.R i) e.active p q) (g : Mat (M.R i) e.active q r) :
    tube e (f.seq g) = tube e f ≫ₐ tube e g :=
  Mat.eval_seq f g

theorem drill_tube (f : Mat (M.R i) (M.bench i).A p q) :
    e.map (M.fire i f) = tube e (drill e f) :=
  drill_eval _ f

/-- Enlarged prefix action still intertwines tested suffix actions,
in every year the supports are right. -/
theorem bore_square (f : Mat (M.R i) e.active p q) (g : Mat (M.R i) (M.bench i).A r s)
    (h : f.Commute (drill e g)) :
    tube e (f.wr r) ≫ₐ e.map (M.fire i (g.wl q)) =
      e.map (M.fire i (g.wl p)) ≫ₐ tube e (f.wr s) := by
  rw [drill_tube, drill_tube, drill_wl, drill_wl, ← tube_seq, ← tube_seq]
  apply congrArg (tube e)
  exact h.interchange

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
