module
public import OAI.NumberTheory.RankCircuits.Backpost.Tube

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena

open NSA

set_option synthInstance.maxSize 4096

variable {g : Scale} {A B : Arena g} {V : A.Obj} {W : B.Obj}

namespace Track

def Couples (t : Track V W) (i : V.Aut) (j : W.Aut) :=
  ∀ x y c, t.Ticket (i x) (j y) c ↔ t.Ticket x y c

theorem couples_one (t : Track V W) : t.Couples 1 1 := fun _ _ _ => Iff.rfl

namespace Couples
variable {t : Track V W} {i i' : V.Aut} {j j' : W.Aut} (h : t.Couples i j)
include h

theorem mul (k : t.Couples i' j') : t.Couples (i*i') (j*j') :=
  fun _ _ _ => (h ..).trans (k ..)

theorem symm : t.symm.Couples j i := fun _ _ _ => h _ _ _

theorem inv : t.Couples i⁻¹ j⁻¹ := by
  intro x y c
  simpa using (h (i⁻¹ x) (j⁻¹ y) c).symm

variable {x u : V.Pt} {y : W.Pt} {c : g.R}

theorem ticket (k : t.Ticket x y c) : t.Ticket (i x) (j y) c := (h ..).mpr k

theorem link (k : t.Link x y) : t.Link (i x) (j y) := h.ticket k

theorem best (k : t.Best x u y c) : t.Best (i x) (i u) (j y) c where
  ticket := h.ticket k.ticket
  le {v _ _} e := by
    rw [i.d,show v.d (i x) = (i⁻¹ v).d x by rw [← i.d (i⁻¹ v),i.apply_inv_apply]]
    exact k.le (h.inv.ticket e)

end Couples
end Track

namespace Tube
variable (t : Tube V W) {i : V.Aut} {j : W.Aut} (h : t.Couples i j) (x : V.Pt)
include h

theorem map_P : t.envelope.P (i x) = i (t.envelope.P x) :=
  ((t.best _).unique (h.best (t.best x))).1

theorem map_ship : t.ship (i x) = j (t.ship x) :=
  ((t.best _).unique (h.best (t.best x))).2.1

theorem map_rent : t.envelope.rent (i x) = t.envelope.rent x :=
  ((t.best _).unique (h.best (t.best x))).2.2

theorem map_D : t.envelope.D (i x) = t.envelope.D x := by
  rw [t.envelope.D_eq,t.envelope.D_eq,t.map_P h,t.map_rent h,i.d]

theorem owe_P (a) : (i (t.envelope.P x)).owe (t.envelope.P x) a ≤ (i x).owe x a := by
  rw [← t.map_P h]
  exact t.envelope.owe ..

theorem owe_ship (a) : (j (t.ship x)).owe (t.ship x) a ≤ (i x).owe x a := by
  rw [← t.map_ship h]
  exact t.ship_owe ..

end Tube
end OAI.NumberTheory.RankCircuits.Arena
