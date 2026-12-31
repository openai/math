module

public import OAI.NumberTheory.Langlands.WireSys.Orthogonal
public import OAI.NumberTheory.Langlands.WireSys.Pull
public import OAI.NumberTheory.Langlands.WireSys.Spectate
import OAI.NumberTheory.Langlands.TensorPP.AssocLCyl
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Spectator independence
-/

public section
namespace OAI.NumberTheory.Langlands.WireSys

universe u

open scoped Ac

variable {C D : Ac.{u}} [Tensor C] [Tensor D]
variable (W : WireSys C) {X Y : C}

theorem pull_discrepancy (F : TFun D C) {A B : D} (p : (W.pull F).pred A) (q : (W.pull F).pred B) :
    (W.pull F).discrepancy p q = W.discrepancy p q := by
  rw [discrepancy, discrepancy, W.pull_rect]
  exact congrArg (· - _) (W.rk_map_hom ..)

variable (H : C) (h : W.mass H = 1)

/-- When the second predicate is broadcast from outside the spectator,
we can identify the rectangle as an original rectangle. -/
theorem rect_spectateEmb (p : (W.spectate H h).pred X) (q : W.pred Y) :
    (W.spectate H h).ten.rect p (W.spectateEmb H h q) =
      W.map (tAssoc H X Y).hom (W.ten.rect p q) := by
  rw [TensorPP.rect, ← Emb.app_lcyl, TensorPP.rect,
    W.map_hom_inf, W.ten.assoc_lcyl]
  rfl

theorem discrepancy_spectateEmb (p : (W.spectate H h).pred X) (q : W.pred Y) :
    (W.spectate H h).discrepancy p (W.spectateEmb H h q) = W.discrepancy p q := by
  rw [discrepancy, discrepancy, W.rect_spectateEmb, Emb.rk_app]
  exact congrArg (· - _) (W.rk_map_hom ..)

theorem discrepancy_spectateEmb_eq_zero [W.Independent]
    (p : (W.spectate H h).pred X) (q : W.pred Y) :
    (W.spectate H h).discrepancy p (W.spectateEmb H h q) = 0 := by
  rw [W.discrepancy_spectateEmb]
  exact W.independent_iff_discrepancy.mp inferInstance ..

end OAI.NumberTheory.Langlands.WireSys
