module

public import OAI.NumberTheory.Langlands.Cloud.Emb
public import OAI.NumberTheory.Langlands.Stored.Center
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Center of a running system

Leaving all data fixed, make through arrows of empty support passive.
Matrices, integral category etc. agree definitionally (object names aside).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac

namespace Wires.Running

universe u

variable {N C : Ac.{u}} [Tensor N] [Abel C] [Depths C] [Measured C]
variable {W : Wires N C} {S : Store} (R : W.Running S)

def centerW : Wires R.stored.center C where
  rank X := W.rank (R.stored.orig X)
  eval d := R.stored.out.seq (W.win d)
  down h X := W.down h (R.stored.orig X)
  down_refl d X := W.down_refl d (R.stored.orig X)
  down_seq h k X := W.down_seq h k (R.stored.orig X)
  down_nat {_ _} h {_ _} f := W.coeff_down (R.stored.coeArrow f) h
  down_epic h X := W.down_epic h (R.stored.orig X)
  down_ker h X := W.down_ker h (R.stored.orig X)
  len_eval d X := W.len_eval d (R.stored.orig X)
  balanced := W.balanced

lemma centerW_int : R.centerW.int = W.int := rfl

lemma centerW_wire : R.centerW.wire = R.stored.out := rfl

instance [W.Rich] : R.centerW.Rich where
  has_rank := W.has_rank
  cover := W.cover
  mds_sub := W.mds_sub
  mds_quot := W.mds_quot

theorem center_natural (d : ℝ) {X X' Y Y' : R.stored.center}
    (f : Mor (W.eval d (R.stored.orig X)) (W.eval d (R.stored.orig X'))) (g : Mor Y Y') :
    (R.activeAt d).wr f (R.stored.orig Y) ≫ₐ W.coeff (R.stored.coeArrow (X' ◁ₐ g)) d =
      W.coeff (R.stored.coeArrow (X ◁ₐ g)) d ≫ₐ (R.activeAt d).wr f (R.stored.orig Y') := by
  -- types defeq only
  have h (U : R.stored.center) :
      W.coeff (R.stored.coeArrow (U ◁ₐ g)) d =
      (R.activeAt d).wl (R.stored.orig U) (W.coeff (R.stored.coeArrow g) d) := by
    exact (congrArg (W.coeff · d) (R.stored.coeArrow_wl U g)).trans (R.coeff_wl ..)
  rw [h, h]
  exact ((R.supports_coeff (R.stored.supports_coeArrow g) d).commute_all f).symm

def centerAt (d : ℝ) : Active (R.centerW.eval d) where
  wr {X X'} f Y := (R.activeAt d).wr (X := R.stored.orig X) (X' := R.stored.orig X') f
    (R.stored.orig Y)
  wr_seq f g _ := (R.activeAt d).wr_seq f g _
  wr_add f g _ := (R.activeAt d).wr_add f g _
  wr_passive f Y := ((congrArg (W.coeff · d) (R.stored.coeArrow_wr f Y)).trans
    (R.coeff_wr ..)).symm
  wr_natural := R.center_natural d
  wr_unit f := (R.activeAt d).wr_unit f
  wr_assoc f _ _ := (R.activeAt d).wr_assoc f _ _

def centerStored (d : ℝ) : Stored S (R.centerAt d) where
  move m {X Y} f := (R.storedAt d).move m (X := R.stored.orig X) (Y := R.stored.orig Y) f
  move_one f := (R.storedAt d).move_one f
  move_mul m n {_ _} f := (R.storedAt d).move_mul m n f
  move_passive m {_ _} f := (R.supports_coeff (R.stored.supports_coeArrow f) d).fix (by
    intro r h; rw [le_bot_iff.mp h, S.act_bot, S.act_bot])
  move_seq m {_ _ _} f g := (R.storedAt d).move_seq m f g
  move_add m {_ _} f g := (R.storedAt d).move_add m f g
  move_wr m {_ _} f Z := (R.storedAt d).move_wr m f (R.stored.orig Z)
  exists_tiny' f := (R.storedAt d).exists_tiny' f
  commute_move {_ _} h {_ _ _ _} f g := (R.storedAt d).commute_move h f g
  inner' {_} ht {_} hm := (R.storedAt d).inner' ht hm

def center : R.centerW.Running S where
  active := R.stored.outer
  stored := R.stored.outerD
  activeAt := R.centerAt
  storedAt := R.centerStored
  coeff_wr := R.coeff_wr
  coeff_move := R.coeff_move
  rank_unit := R.rank_unit
  rank_tensor := R.rank_tensor
  rk_wr := R.rk_wr

lemma HasHandles.center {R : W.Running S} (h : R.HasHandles) : R.center.HasHandles := by
  intro t ht
  obtain ⟨E, hE, s, hs⟩ := h t ht
  exact ⟨R.stored.into E, hE, s, hs.supports, hs.invol, hs.release⟩

/-- In the centered running structure, passive means support-free. -/
lemma center_passive {X Y : R.stored.center} (f : R.centerW.Mat X Y) :
    (∃ g, R.centerW.wire.map g = f) ↔ R.center.stored.Supports ⊥ f := by
  constructor
  · rintro ⟨g, rfl⟩
    exact R.center.stored.supports_passive ..
  · intro h
    exact ⟨R.stored.centerMk f h, rfl⟩

end Wires.Running

namespace Cloud

variable (B : Cloud)

/-- Make empty-support arrows passive. -/
def center : Cloud where
  N := B.R.stored.center
  C := B.C
  W := B.R.centerW
  S := B.S
  R := B.R.center
  handles := B.handles.center

instance [B.Central] : B.center.Central where
  toTau := inferInstanceAs (Tau B.C)
  tau_range' := Central.tau_range' (B := B)
  tau_ker' := Central.tau_ker' (B := B)
  wr' := Central.wr' (B := B)
  move' := Central.move' (B := B)


/-- Canonical centering. -/
def intoCenter : Emb B B.center where
  F := B.R.stored.into
  mat f := f
  mat_wire _ := rfl
  mat_seq _ _ := rfl
  mat_add _ _ := rfl
  mat_rk _ _ := rfl
  wr_square f Z :=
    (Mor.seq_aid (B.R.active.wr f Z)).trans (Mor.aid_seq _).symm

lemma intoCenter_central [B.Central] : B.intoCenter.Central :=
  fun _ _ => rfl

lemma intoCenter_move (a : B.S.Move) : B.intoCenter.Move a a :=
  fun _ _ _ => rfl

end Cloud
end OAI.NumberTheory.Langlands
