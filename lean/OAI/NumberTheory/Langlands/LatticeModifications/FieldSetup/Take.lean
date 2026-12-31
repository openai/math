module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Normal
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape.HorizonRead

/-!
# Phase consistency: physical reading in terms of an unturned state
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Matrix Digit

variable {p : Nat.Primes}
local notation "R" => FrameC p
local notation "P" => logP p.val

namespace Coil

lemma ft_single (z : Rˣ) (r u : ℝ) (k : ℤ) :
    ft p k (single z r (u + k*P)) = single z r u := by
  unfold single
  rw [after_turn', after_turn', map_div]
  rw [← mul_div_mul_left_eq_div _ _ ((pTag p).z ^ k), ← load_turn, ← load_turn,
    add_sub_cancel, add_sub_cancel]

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

set_option backward.isDefEq.respectTransparency.types false in
lemma ft_amplitude (d : S.Dial) (z : S.clock.Panel → Rˣ) (b) (u : ℝ) (k : ℤ) :
    ft p k (amplitude d z b (u + k*P)) = amplitude d z b u := by
  cases b <;> simp only [amplitude, main, aux, leg, extra, map_prod, map_mul, map_pow, ft_single]

end Coil

namespace Scope.Plate

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {a : S.QuakeShape} {s : Bool}
  (X : l.Plate a s) (d : S.Dial)

local notation "sc" => GeneralLinearGroup.scalar

set_option backward.isDefEq.respectTransparency.types false in
lemma pose_none (t) (w : a.Horizon s none) :
    X.pose d t (X.frame w) = Fr.rat X.mainRat * sc _ (Coil.amplitude d X.z none t) *
      l.combine (X.vertex ((a.profile s).reading w).1, X.vertex ((a.profile s).reading w).2) := by
  rw [pose, stage, combine_fill, ← mul_assoc, ← mul_assoc]; rfl

lemma pose_some (t) (i : S.clock.Aux) (w : a.Horizon s (some i)) :
    X.pose d t (X.frame w) = sc _ (Coil.amplitude d X.z (some i) t) *
      (if (a.profile s).active i w then MGL.contragredient (X.aux i) else 1) := by
  have hr : X.ref (some i) = 1 := rfl
  have hs : l.splitBasis (some i) = 1 := rfl
  erw [pose, stage, hr, map_one, one_mul, hs, mul_one, inv_one, mul_one]
  have he : (S.rack (some i)).fill (X.frame w) = X.frame w () () :=
    Shelf.one_fill _
  erw [he]
  rfl

variable {d}

set_option backward.isDefEq.respectTransparency.types false in
lemma traj_eq_take (hd : Cursor.Ready (a.arr s) p d)
    {b} {w : a.Horizon s b} {u : ℝ} {k : ℤ}
    (hw : (a.slab p s d.color w).Hit p k u) :
    (X.traj d b).M u = X.take d (u + k*P) k (X.frame w) := by
  rw [take]
  cases b with
  | none =>
    rw [pose_none, map_mul, map_mul, Coil.twist_rat, Coil.twist_scalar, Coil.ft_amplitude]
    change X.mainM d u = _
    rw [mainM, a.read_main hd hw]
    rfl
  | some i =>
    rw [pose_some, map_mul, Coil.twist_scalar, Coil.ft_amplitude]
    change X.auxM d i u = _
    rw [auxM, a.read_aux hd i hw,auxAt]
    split
    · rfl
    · rw [map_one]
      rfl

end Scope.Plate
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
