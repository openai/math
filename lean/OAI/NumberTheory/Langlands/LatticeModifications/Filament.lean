module

public import OAI.NumberTheory.Langlands.LatticeModifications.Graded.Hom
public import OAI.NumberTheory.Langlands.LatticeModifications.Eval
import OAI.NumberTheory.Langlands.LatticeModifications.CoatDefs

/-!
# Change of gears

Pushing raw matrices along a coefficient map; commuting with evaluating.
This file uses a law-free family (`Filament`) of arrows on graded pieces,
certified to be `Graded.Hom` by `Filament.Law` in good years.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

variable {N : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable {R S : Graded N G}

structure Filament (R S : Graded N G) where
  app (g) : Mor (R.v g) (S.v g)

namespace Filament

variable (π : Filament R S)

def Split : Prop := ∀ g, ∃ r, π.app g ≫ₐ r = aid _

structure Law : Prop where
  unit : R.unit.hom ≫ₐ π.app 0 = S.unit.hom
  mul {g h k} (e : g + h = k) :
    R.mul e ≫ₐ π.app k = π.app g ⊗ₐ π.app h ≫ₐ S.mul e

def hom (s : π.Law) : R.Hom S := ⟨π.app, s.unit, s.mul⟩

def atom (x : Atom N G) : Mor (x.val R) (x.val S) := x.aux ◁ₐ π.app x.g

def pkt (p : Pkt N G) : Mor (p.val R) (p.val S) :=
  bipro.map fun i => π.atom (p.term i)

theorem pkt_proj (p : Pkt N G) (i) :
    π.pkt p ≫ₐ p.proj S i = p.proj R i ≫ₐ π.atom (p.term i) :=
  bipro.map_proj _ _

theorem incl_pkt (p : Pkt N G) (i) :
    p.incl R i ≫ₐ π.pkt p = π.atom (p.term i) ≫ₐ p.incl S i :=
  bipro.incl_map _ _

variable {C : Ac.{0}} {F : AF N C} {a : Active F}
variable {X Y Z : N} {g h k : G} {x y z : Atom N G} {p q : Pkt N G}

def car (f : Car R a g X Y) : Car S a g X Y :=
  Car.mk (f.arr ≫ₐ F.map (Y ◁ₐ π.app g))

abbrev ent (f : Ent R a x y) : Ent S a x y := π.car f

def mat (f : Mat R a p q) : Mat S a p q := fun i j => π.ent (f.at i j)

theorem mat_at (f : Mat R a p q) (i j) :
    (π.mat f).at i j = π.ent (f.at i j) := rfl

theorem arr_car (f : Car R a g X Y) :
    (π.car f).arr = f.arr ≫ₐ F.map (Y ◁ₐ π.app g) := rfl

theorem car_zero : π.car (0 : Car R a g X Y) = 0 := by
  apply Car.ext
  rw [arr_car, Car.arr_zero, Car.arr_zero, Mor.zero_seq]

theorem car_add (f f' : Car R a g X Y) :
    π.car (f + f') = π.car f + π.car f' := by
  apply Car.ext
  rw [arr_car, Car.arr_add, Mor.add_seq, Car.arr_add, arr_car, arr_car]

theorem car_regrade (f : Car R a g X Y) (e : g = h) :
    π.car (f.regrade e) = (π.car f).regrade e := by cases e; rfl

theorem ent_zero : π.ent (0 : Ent R a x y) = 0 := π.car_zero

variable {π}

namespace Law

variable (s : π.Law)
include s

private theorem car_push (f : Car R a g X Y) : π.car f = f.push (π.hom s) := rfl

theorem ent_eval (f : Ent R a x y) :
    f.eval ≫ₐ F.map (π.atom y) =
      F.map (π.atom x) ≫ₐ (π.ent f).eval :=
  Car.push_act (π.hom s) f (add_sub_cancel x.g y.g)

theorem mat_eval (f : Mat R a p q) :
    f.eval ≫ₐ F.map (π.pkt q) =
      F.map (π.pkt p) ≫ₐ (π.mat f).eval := by
  apply Pkt.map_ext_in
  intro j
  apply Pkt.map_ext_out
  intro i
  conv =>
    lhs
    rw [Mor.seq_assoc _ _ (F.map (q.proj S j)), ← AF.map_seq, pkt_proj, AF.map_seq,
      ← Mor.seq_assoc f.eval, ← Mor.seq_assoc, Mat.eval_cell, s.ent_eval]
  conv =>
    rhs
    rw [Mor.seq_assoc (F.map (π.pkt p)), ← Mor.seq_assoc, ← AF.map_seq, incl_pkt,
      AF.map_seq, Mor.seq_assoc, Mat.eval_cell, mat_at]

theorem ent_ofEq (a : Active F) (e : x.g = y.g) (f : Mor (F x.aux) (F y.aux)) :
    π.ent (Ent.ofEq _ a e f) = Ent.ofEq _ a e f := by
  unfold ent Ent.ofEq
  rw [car_regrade, s.car_push, Car.push_pure]

theorem ent_id (a : Active F) (x : Atom N G) : π.ent (Ent.id _ a x) = Ent.id _ a x :=
  s.ent_ofEq ..

theorem ent_wl (z) (f : Ent R a x y) : π.ent (f.wl z) = (π.ent f).wl z := by
  unfold ent Ent.wl
  rw [car_regrade, s.car_push, Car.push_whiskL, ← s.car_push]

theorem ent_wr (f : Ent R a x y) (z) : π.ent (f.wr z) = (π.ent f).wr z := by
  unfold ent Ent.wr
  rw [car_regrade, s.car_push, Car.push_whiskR, ← s.car_push]

theorem mat_wl (r) (f : Mat R a p q) : π.mat (f.wl r) = (π.mat f).wl r := by
  apply Mat.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [mat_at]
  by_cases e : i = k
  · subst k
    simp only [Mat.at, Mat.wl, onlyAt_same, s.ent_wl]; rfl
  simp only [Mat.at, Mat.wl, onlyAt_ne _ _ e, ent_zero]

theorem mat_wr (f : Mat R a p q) (r) : π.mat (f.wr r) = (π.mat f).wr r := by
  apply Mat.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [mat_at]
  by_cases e : j = l
  · subst l
    simp only [Mat.at, Mat.wr, onlyAt_same, s.ent_wr]; rfl
  simp only [Mat.at, Mat.wr, onlyAt_ne _ _ e, ent_zero]

end Law

theorem Split.pkt (s : π.Split) (p : Pkt N G) :
    ∃ r, π.pkt p ≫ₐ r = aid _ := by
  choose e he using s
  let ρ : Filament S R := ⟨e⟩
  have ha (x : Atom N G) : π.atom x ≫ₐ ρ.atom x = aid _ := by
    unfold atom; erw [← wl_seq, he, tMap_aid]; rfl
  refine ⟨ρ.pkt p, ?_⟩
  unfold Filament.pkt
  apply bipro.ext_in
  intro i
  erw [Mor.seq_assoc, bipro.map_proj, bipro.map_proj_seq, ha, Mor.seq_aid, Mor.aid_seq]

end Filament
end OAI.NumberTheory.Langlands.LatticeModifications
