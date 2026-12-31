module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.NC
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.QualifyTurn
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad.Wire
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad.Tensor

/-!
# Action on neutral cells
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {R : Arith} [R.NeutralTensor]
variable {H : Type} [Group H] (d : R.wires.SubRightAct H)
variable (A : R.N)

theorem member_top : Member d A ⊤ := d.sub.top
theorem member_bot : Member d A ⊥ := d.sub.bot
theorem turn_bot (z) : turn d A z ⊥ = ⊥ := d.eval_bot _

theorem turn_top (z) : turn d A z ⊤ = ⊤ := by
  change d.eval z (d.sub.incl (⊤ : d.sub.sys.pred A)) = _
  rw [d.eval_incl, RawPP.Hom.app_top]
  rfl

namespace Member
variable {A d} {X Y : NC A}

theorem rk_turn (h : Member d A X) (z) : rk (turn d A z X) = rk X := by
  change rk (d.eval (X := A) z X) = _
  erw [d.eval_of_mem _ h, Emb.rk_app, Emb.rk_app]
  rfl

theorem sup (h : Member d A X) (k : Member d A Y) :
    Member d A (X ⊔ Y) :=
  d.sub.sup h k

theorem turn_sup (h : Member d A X) (k : Member d A Y) (z) :
    turn d A z (X ⊔ Y) = turn d A z X ⊔ turn d A z Y := by
  let x : d.sub.sys.pred A := ⟨_,h⟩
  let y : d.sub.sys.pred A := ⟨_,k⟩
  change d.eval z (d.sub.incl (x ⊔ y)) = d.eval z (d.sub.incl x) ⊔ d.eval z (d.sub.incl y)
  simp only [d.eval_incl]
  simp only [RawPP.Hom.app_sup]

theorem inf (h : Member d A X) (k : Member d A Y) :
    Member d A (X ⊓ Y) :=
  d.sub.inf h k

theorem turn_inf (h : Member d A X) (k : Member d A Y) (z) :
    turn d A z (X ⊓ Y) = turn d A z X ⊓ turn d A z Y := by
  let x : d.sub.sys.pred A := ⟨_,h⟩
  let y : d.sub.sys.pred A := ⟨_,k⟩
  change d.eval z (d.sub.incl (x ⊓ y)) = d.eval z (d.sub.incl x) ⊓ d.eval z (d.sub.incl y)
  simp only [d.eval_incl]
  simp only [RawPP.Hom.app_inf]

theorem wl_mem (h : Member d A X) (C) :
    Member d (A ⊗ₒ C) (wl A C X) := by
  rw [wl, ← Pad.right_pad]
  exact Pad.member _ h

theorem turn_wl (h : Member d A X) (C z) :
    turn d (A ⊗ₒ C) z (wl A C X) = wl A C (turn d A z X) := by
  rw [wl, ← Pad.right_pad, Pad.turn_pad _ h, Pad.right_pad]

theorem wr_mem (h : Member d A X) (C) :
    Member d (C ⊗ₒ A) (wr C A X) := by
  rw [wr, ← Pad.left_pad]
  exact Pad.member _ h

theorem turn_wr (h : Member d A X) (C z) :
    turn d (C ⊗ₒ A) z (wr C A X) = wr C A (turn d A z X) := by
  rw [wr, ← Pad.left_pad, Pad.turn_pad _ h, Pad.left_pad]

variable {C : R.N} {M : NC C}

theorem tile_mem (h : Member d A X) (k : Member d C M) :
    Member d (A ⊗ₒ C) (tile A C X M) :=
  (h.wl_mem C).inf (k.wr_mem A)

theorem turn_tile (h : Member d A X) (k : Member d C M) (z) :
    turn d (A ⊗ₒ C) z (tile A C X M) = tile A C (turn d A z X) (turn d C z M) := by
  rw [tile, (h.wl_mem C).turn_inf (k.wr_mem A), h.turn_wl, k.turn_wr]; rfl

end Member
end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
