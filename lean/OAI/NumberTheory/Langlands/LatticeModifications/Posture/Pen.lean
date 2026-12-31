module

public import OAI.NumberTheory.Langlands.LatticeModifications.Payload
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.Streams
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Payload writer rules
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable {R : Graded N G} {F : AF N C} {A : Active F}
variable {X Y Z : N} {g h k : G}
variable {x y z : Atom N G} {p q r : Pkt N G}

namespace Posture

variable {g' k' j : G}
variable (a : Posture x g X) (b : Posture y k Y)
variable (f : Mor (F X) (F (R.v h ⊗ₒ Y)))

theorem iso_same_inv (d : IsoA X x.aux) :
    ((⟨rfl,d⟩ : Posture x x.g X).iso R).inv =
      (tBraid _ _).inv ≫ₐ R.v x.g ◁ₐ d.inv := rfl

theorem read_write (e : g + h = k) :
    a.read b (write R A a b f e) =
      Payload.act A f (R.mul e) := by
  rcases a with ⟨s,x'⟩
  rcases b with ⟨t,y'⟩
  subst g k
  simp only [read, iso_same, iso_same_inv, write, Ent.eval, Car.act_regrade]
  simp only [Car.act, writeCar, Car.arr_mk, Graded.join, Payload.act]
  rw [R.braid e ((add_comm h _).trans e)]
  streams A [aid _]
  · conv => rhs; rw [← y'.hom_inv]
    strings
  · conv => rhs; rw [← tMap_aid, ← x'.hom_inv]
    strings

theorem write_via {X' Y'} (d₁ : IsoA X' X) (d₂ : IsoA Y' Y) (e : g + h = k) :
    write R A (a.via d₁) (b.via d₂) (Payload.via f d₁ d₂) e = write R A a b f e := by
  unfold write
  congr 1
  apply Car.ext
  simp only [writeCar, Car.arr_mk, via, Payload.via, IsoA.trans]
  simp only [wl_seq, AF.map_seq, Mor.seq_assoc]
  rw [← Mor.seq_assoc (F.map d₁.inv), ← Mor.seq_assoc (F.map (R.v h ◁ₐ d₂.inv)),
    ← F.map_seq _ d₁.hom, ← F.map_seq (_ ◁ₐ d₂.inv), ← wl_seq]
  simp

theorem whiskR_regrade (w : Car R A h X Y) (e : h = g) :
    (w.regrade e).whiskR Z = (w.whiskR Z).regrade e := by subst g; rfl

theorem whiskL_regrade (w : Car R A h X Y) (e : h = g) :
    (w.regrade e).whiskL Z = (w.whiskL Z).regrade e := by subst g; rfl

theorem wr_write (c : Posture z j Z) (e : g + h = k)
    (e₁ : g + j = g') (e₂ : k + j = k') :
    (write R A a b f e).wr z =
    write R A (a.mul c e₁) (b.mul c e₂) (Payload.wr A f Z)
      (by rw [← e₁, add_right_comm, e, e₂]) := by
  rw [write, write, Ent.wr, whiskR_regrade, Car.regrade_regrade]
  congr 1
  apply Car.ext
  simp only [Car.whiskR, Car.whiskL, writeCar, Car.arr_mk, mul, Payload.wr]
  streams A [c.aux.inv]
  · conv => lhs; rw [← c.aux.inv_hom]
    strings
  · strings

theorem wl_write (c : Posture z j Z) (e : g + h = k)
    (e₁ : j + g = g') (e₂ : j + k = k') :
    (write R A a b f e).wl z =
    write R A (c.mul a e₁) (c.mul b e₂) (Payload.wl A f Z)
      (by rw [← e₁, add_assoc, e, e₂]) := by
  rw [write, write, Ent.wl, whiskL_regrade, Car.regrade_regrade]
  congr 1
  apply Car.ext
  simp only [Car.whiskL, writeCar, Car.arr_mk, mul, Payload.wl]
  streams A [c.aux.inv]
  · conv => lhs; rw [← c.aux.inv_hom]
    strings
  · strings

variable {a b f}

namespace Writes

variable {t : Ent R A x y} (w : a.Writes b f t)
include w

theorem gain : g + h = k := w.choose

theorem eq : t = write R A a b f w.gain := w.choose_spec.symm

theorem read : a.read b t = Payload.act A f (R.mul w.gain) := by rw [← read_write a b,← w.eq]

theorem wr (c : Posture z j Z) (e₁ : g + j = g') (e₂ : k + j = k') :
    (a.mul c e₁).Writes (b.mul c e₂) (Payload.wr A f Z) (t.wr z) := by
  rw [w.eq, wr_write a b f c _ e₁ e₂]
  exact ⟨_,rfl⟩

theorem wl (c : Posture z j Z) (e₁ : j + g = g') (e₂ : j + k = k') :
    (c.mul a e₁).Writes (c.mul b e₂) (Payload.wl A f Z) (t.wl z) := by
  rw [w.eq, wl_write a b f c _ e₁ e₂]
  exact ⟨_,rfl⟩

theorem via {X' Y'} (d₁ : IsoA X' X) (d₂ : IsoA Y' Y) :
    (a.via d₁).Writes (b.via d₂) (Payload.via f d₁ d₂) t :=
  ⟨w.gain,(write_via ..).trans w.eq.symm⟩

end Writes
end Posture

end OAI.NumberTheory.Langlands.LatticeModifications
