module

public import OAI.NumberTheory.ShaFiniteness.Tape.Loss

/-!
# Two comparisons of degrees using order of reductions
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Tape
open Filter Topology OAI.NumberTheory.HeckeWeil.AR Stage Stage.Obj Tower

variable {D : Script} {S : Square D} (t : Tape S)

variable {X Y : t.Cut}

theorem deg_diff_mono {A B} (h : ∀ v, t.lat A v ≤ t.lat B v)
    (k : ∀ v, t.red v X ≤ t.red v Y) :
    t.deg B X - t.deg A X ≤ t.deg B Y - t.deg A Y := by
  rw [deg_sub,deg_sub, ← sub_nonneg, ← finsum_sub_distrib
    (t.idx_support_finite ..) (t.idx_support_finite ..)]
  exact finsum_nonneg fun v => sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (Sub.idx_mono (k v) (h v)) v.2.weight_pos.le)

theorem deg_cons_rank {m : Move D.K t.Cut}
    (h : t.red m.v m.X ≤ t.red m.v X) (B) :
    t.deg (m :: B) X = t.deg B X -
      m.cost * ((t.red m.v X).rank - (t.red m.v m.X).rank) := by
  rw [deg_cons,Sub.idx_move h m.nonneg,Move.cost]
  ring

end OAI.NumberTheory.ShaFiniteness.Tape
