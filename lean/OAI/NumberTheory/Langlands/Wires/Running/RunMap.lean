module

public import OAI.NumberTheory.Langlands.Wires.Running.Active
public import OAI.NumberTheory.Langlands.Wires.MatMap
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Running matrix maps

Whiskering and renaming are scaling matrix maps.
For rich systems, extend both to all modules.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Wires.Running

open scoped Ac

universe u

variable {N C : Ac.{u}} [Tensor N] [Abel C] [Measured C] [Depths C]
variable {W : Wires N C} {S : Store} (R : W.Running S) {X Y : N}

def whiskMM (Z : N) : W.MatMap W (tRight Z) where
  app a := R.active.wr a Z
  app_wire a := R.active.wr_passive a Z
  app_seq a b := R.active.wr_seq a b Z
  app_add a b := R.active.wr_add a b Z

def moveMM (m : S.Move) : W.MatMap W (.id N) where
  app a := R.stored.move m a
  app_wire a := R.stored.move_passive m a
  app_seq a b := R.stored.move_seq m a b
  app_add a b := R.stored.move_add m a b

@[simp] theorem whiskMM_app (Z : N) (a : W.Mat X Y) :
    (R.whiskMM Z).app a = R.active.wr a Z := rfl

@[simp] theorem moveMM_app (m) (a : W.Mat X Y) :
    (R.moveMM m).app a = R.stored.move m a := rfl

@[simp]
theorem rk_move (m : S.Move) {d} (a : Mor (W.eval d X) (W.eval d Y)) :
    (len C).rk ((R.storedAt d).move m a) = (len C).rk a := by
  obtain ⟨r, hr, ha⟩ := (R.storedAt d).exists_tiny a
  obtain ⟨k, _, _, _, hkr, hk⟩ := S.extend m hr
  rw [← ha hkr]
  obtain ⟨u, _, hu⟩ := (R.storedAt d).inner (hr.sup (hr.act m)) hk
  have h := congrArg (len C).rk (hu a).symm
  rw [← Active.wlIso_hom, ← Active.wlIso_hom,
    Length.rk_epic_seq _ (IsoA.hom_epic _), Length.rk_seq_monic _ _ (IsoA.hom_monic _),
    rk_wr, rk_wr, R.rank_unit, mul_one, mul_one] at h
  exact h

theorem whisk_scales (Z : N) : (R.whiskMM Z).Scales (W.rank Z) := by
  intro d X Y a
  change (len C).rk (W.coeff (R.active.wr a Z) d) = _
  rw [coeff_wr, rk_wr]

theorem move_scales (m : S.Move) : (R.moveMM m).Scales 1 := by
  intro d X Y a
  change (len C).rk (W.coeff (R.stored.move m a) d) = _
  rw [coeff_move, rk_move, mul_one]

variable [ExtensionKit.{u,u}] [W.Rich]

def whiskEx (Z : N) : (R.whiskMM Z).Extension :=
  (R.whiskMM Z).extend (R.whisk_scales Z)

def moveEx (m : S.Move) : (R.moveMM m).Extension :=
  (R.moveMM m).extend (R.move_scales m)

/-- Cylinder a window subobject. -/
def cyl (Z : N) {d} (p : Sb (W.eval d X)) : Sb (W.eval d (X ⊗ₒ Z)) :=
  (R.whiskEx Z).sub p

/-- Rename a window subobject. -/
def moveSb (m : S.Move) {d} (p : Sb (W.eval d X)) : Sb (W.eval d X) :=
  (R.moveEx m).sub p

@[simp]
theorem len_whisk (Z : N) (P : C) : len C ((R.whiskEx Z).fn P) = len C P * W.rank Z :=
  (R.whiskEx Z).len_fn (R.whisk_scales Z) P

@[simp]
theorem len_move (m : S.Move) (P : C) : len C ((R.moveEx m).fn P) = len C P :=
  ((R.moveEx m).len_fn (R.move_scales m) P).trans (mul_one _)

end OAI.NumberTheory.Langlands.Wires.Running
