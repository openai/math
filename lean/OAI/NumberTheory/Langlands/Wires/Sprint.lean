module

public import OAI.NumberTheory.Langlands.Wires.Running.Active
public import OAI.NumberTheory.Langlands.Wires.Size
import OAI.NumberTheory.Langlands.Wires.Free
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Through data sufficient for running

In a rich system, given active structure on through matrices with the
expected scaling, reduce it to every window.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Wires

open scoped Ac
universe u

variable {N C : Ac.{u}} [Abel C] [Measured C] [Depths C] [Tensor N]

public structure Sprint (W : Wires N C) (S : Store) where
  active : Active W.wire
  stored : Stored S active
  rank_unit : W.rank (tUnit N) = 1
  rank_tensor (X Y : N) : W.rank (X ⊗ₒ Y) = W.rank X * W.rank Y
  crk_wr {X Y : N} (f : W.Mat X Y) (Z : N) (d : ℝ) :
    W.crk d (active.wr f Z) = W.crk d f * W.rank Z
  crk_move (m : S.Move) {X Y : N} (f : W.Mat X Y) (d : ℝ) :
    W.crk d (stored.move m f) = W.crk d f

namespace Sprint

variable {W : Wires N C}
variable {S : Store} (T : W.Sprint S)
variable {X Y : N} {d : ℝ}

omit [Tensor N] in
private lemma crk_congr {X' Y' : N}
    (s : W.Mat X Y → W.Mat X' Y')
    (add : ∀ f g, s (f+g) = s f + s g)
    (zero : ∀ f, W.crk d f = 0 → W.crk d (s f) = 0)
    {f g} (h : W.coeff f d = W.coeff g d) :
    W.coeff (s f) d = W.coeff (s g) d := by
  rw [← sub_add_cancel f g, add, coeff_add, add_eq_right]
  apply (len_faithful C).rk_eq_zero.mp
  apply zero
  apply (len_faithful C).rk_eq_zero.mpr
  rw [← add_left_inj (W.coeff g d), ← coeff_add, sub_add_cancel, zero_add]
  exact h

variable [W.Rich]

def wr (f : Mor (W.eval d X) (W.eval d Y)) (Z : N) :=
  W.coeff (T.active.wr (W.lift f).choose Z) d

def move (m : S.Move) (f : Mor (W.eval d X) (W.eval d Y)) :=
  W.coeff (T.stored.move m (W.lift f).choose) d

lemma wr_coeff (f : W.Mat X Y) (Z : N) :
    T.wr (W.coeff f d) Z = W.coeff (T.active.wr f Z) d :=
  crk_congr (fun g => T.active.wr g Z) (fun _ _ => T.active.wr_add ..)
    (fun _ h => by rw [T.crk_wr, h, zero_mul]) (W.lift _).choose_spec

lemma move_coeff (m : S.Move) (f : W.Mat X Y) :
    T.move m (W.coeff f d) = W.coeff (T.stored.move m f) d :=
  crk_congr (T.stored.move m) (T.stored.move_add _)
    (fun _ h => by rw [T.crk_move,h]) (W.lift _).choose_spec

public def activeAt (d : ℝ) : Active (W.eval d) where
  wr := T.wr
  wr_seq f g Z := by
    obtain ⟨_,rfl⟩ := W.lift f
    obtain ⟨_,rfl⟩ := W.lift g
    rw [← coeff_seq, wr_coeff, wr_coeff, wr_coeff, T.active.wr_seq, coeff_seq]
  wr_add f g Z := by
    obtain ⟨_,rfl⟩ := W.lift f
    obtain ⟨_,rfl⟩ := W.lift g
    rw [← coeff_add, wr_coeff, wr_coeff, wr_coeff, T.active.wr_add, coeff_add]
  wr_passive f Z := by rw [← coeff_wire, wr_coeff, T.active.wr_passive, coeff_wire]
  wr_natural f g := by
    obtain ⟨_,rfl⟩ := W.lift f
    rw [wr_coeff, wr_coeff, ← coeff_wire, ← coeff_wire,
        ← coeff_seq, T.active.wr_natural, coeff_seq]
  wr_unit f := by
    obtain ⟨_,rfl⟩ := W.lift f
    rw [wr_coeff, ← coeff_wire, ← coeff_wire, ← coeff_seq, T.active.wr_unit, coeff_seq]
  wr_assoc f Y Z := by
    obtain ⟨_,rfl⟩ := W.lift f
    rw [wr_coeff, wr_coeff, wr_coeff, ← coeff_wire, ← coeff_wire, ← coeff_seq,
        T.active.wr_assoc, coeff_seq]

public lemma wrAT (f : W.Mat X Y) (Z : N) (d : ℝ) :
    (T.activeAt d).wr (W.coeff f d) Z = W.coeff (T.active.wr f Z) d :=
  T.wr_coeff ..

lemma wlAT (Z : N) (f : W.Mat X Y) :
    (T.activeAt d).wl Z (W.coeff f d) = W.coeff (T.active.wl Z f) d := by
  simp only [Active.wl, coeff_seq, coeff_wire, wrAT]

public def storedAt (d : ℝ) : Stored S (T.activeAt d) where
  move m _ _ f := T.move m f
  move_one f := by
    obtain ⟨_,rfl⟩ := W.lift f
    rw [move_coeff, T.stored.move_one]
  move_mul m n := by
    intro _ _ f
    obtain ⟨_,rfl⟩ := W.lift f
    rw [move_coeff, move_coeff, move_coeff, T.stored.move_mul]
  move_passive m := by
    intro _ _ f
    rw [← coeff_wire, move_coeff, T.stored.move_passive]
  move_seq m := by
    intro _ _ _ f g
    obtain ⟨_,rfl⟩ := W.lift f
    obtain ⟨_,rfl⟩ := W.lift g
    rw [← coeff_seq, move_coeff, move_coeff, move_coeff, T.stored.move_seq, coeff_seq]
  move_add m := by
    intro _ _ f g
    obtain ⟨_,rfl⟩ := W.lift f
    obtain ⟨_,rfl⟩ := W.lift g
    rw [← coeff_add, move_coeff, move_coeff, move_coeff, T.stored.move_add, coeff_add]
  move_wr m := by
    intro _ _ f Z
    obtain ⟨_,rfl⟩ := W.lift f
    rw [wrAT, move_coeff, move_coeff, wrAT, T.stored.move_wr]
  exists_tiny' f := by
    obtain ⟨f,rfl⟩ := W.lift f
    obtain ⟨r,hr,h⟩ := T.stored.exists_tiny f
    exact ⟨r,hr,fun e => by rw [move_coeff, move_coeff, h e]⟩
  commute_move hd := by
    intro _ _ _ _ f g
    obtain ⟨f,rfl⟩ := W.lift f
    obtain ⟨g,rfl⟩ := W.lift g
    rw [move_coeff, move_coeff, Active.Commute, wrAT, wrAT, wlAT, wlAT,
        ← coeff_seq, ← coeff_seq]
    exact congrArg (fun x => W.coeff x d) (T.stored.commute_move hd f g)
  inner' ht := by
    intro m hm
    obtain ⟨e,he,eq⟩ := T.stored.inner ht hm
    let i : IsoA (W.eval d (tUnit N)) (W.eval d (tUnit N)) := (W.win d).iso e
    have hi : i.hom = W.coeff e.hom d := rfl
    refine ⟨i,fun h => by rw [hi, move_coeff, move_coeff, he h], ?_⟩
    intro _ _ f
    obtain ⟨_,rfl⟩ := W.lift f
    rw [hi, move_coeff, wrAT, wrAT, wlAT, wlAT, ← coeff_seq, eq, coeff_seq]

public lemma moveAT (m : S.Move) (f : W.Mat X Y) (d : ℝ) :
    (T.storedAt d).move m (W.coeff f d) = W.coeff (T.stored.move m f) d :=
  T.move_coeff ..

public lemma rk_wrAT (f : Mor (W.eval d X) (W.eval d Y)) (Z : N) :
    (len C).rk ((T.activeAt d).wr f Z) = (len C).rk f * W.rank Z := by
  obtain ⟨g,rfl⟩ := W.lift f
  rw [wrAT]
  exact T.crk_wr ..

/-- Run using reductions on fixed windows. -/
@[expose] public def run : W.Running S where
  active := T.active
  stored := T.stored
  activeAt := T.activeAt
  storedAt := T.storedAt
  coeff_wr f Z d := (T.wrAT f Z d).symm
  coeff_move m _ _ f d := (T.moveAT m f d).symm
  rank_unit := T.rank_unit
  rank_tensor := T.rank_tensor
  rk_wr := T.rk_wrAT

end Sprint
end OAI.NumberTheory.Langlands.Wires
