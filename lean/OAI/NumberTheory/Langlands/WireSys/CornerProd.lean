module

public import OAI.NumberTheory.Langlands.WireSys.Corner
public import OAI.NumberTheory.Langlands.AcBasic
public import OAI.NumberTheory.Langlands.RawPP.PPOps
import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal
import OAI.NumberTheory.Langlands.RankPP.Transport
import Mathlib.Tactic.Linarith

/-!
# Direct sums in corners
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac
open bip

variable {C : Ac} [Tensor C] (W : WireSys C) {A X Y : C}

theorem rk_prod (p : W.pred X) (q : W.pred Y) :
    rk (W.prod p q) = rk p + rk q :=
  W.len.prod p q

theorem mass_bip (X Y : C) : W.mass (bip X Y) = W.mass X + W.mass Y := by
  have h := W.rk_prod (⊤ : W.pred X) (⊤ : W.pred Y)
  rwa [RawPP.prod, W.pre_top, W.pre_top, top_inf_eq] at h

private theorem map_le_prod (p : W.pred (A ⊗ₒ bip X Y))
    (x : W.pred (A ⊗ₒ X)) (y : W.pred (A ⊗ₒ Y))
    (hx : W.map (A ◁ₐ fst) p ≤ x) (hy : W.map (A ◁ₐ snd) p ≤ y) :
    W.map ((tLeft A).bipIso X Y).hom p ≤ W.prod x y := by
  refine le_inf (W.map_le_iff.mp ?_) (W.map_le_iff.mp ?_)
  · rw [← W.map_seq, AF.bipIso_hom_fst]
    exact hx
  · rw [← W.map_seq, AF.bipIso_hom_snd]
    exact hy

theorem cyl_bip (p : W.pred A) (X Y : C) :
    W.map ((tLeft A).bipIso X Y).hom (W.ten.cyl _ p) =
      W.prod (W.ten.cyl X p) (W.ten.cyl Y p) := by
  apply eq_of_le_of_rk_ge
  · exact W.map_le_prod _ _ _ (W.ten.cyl_nat _ _) (W.ten.cyl_nat _ _)
  · rw [rk_prod, W.rk_map_hom, rk_cyl, rk_cyl, rk_cyl, mass_bip, mul_add]

variable {W}

theorem Corner.raw_prod (c : W.Corner A) (p : c.sys.pred X) (q : c.sys.pred Y) :
    W.map ((tLeft A).bipIso X Y).hom (c.raw (c.sys.prod p q)) = W.prod (c.raw p) (c.raw q) := by
  apply eq_of_le_of_rk_ge
  · apply W.map_le_prod
    · rw [W.map_le_iff, RawPP.prod, raw_inf, raw_pre]
      exact inf_le_left.trans inf_le_left
    · rw [W.map_le_iff, RawPP.prod, raw_inf, raw_pre c _ q]
      exact inf_le_right.trans inf_le_left
  · rw [rk_prod, W.rk_map_hom]
    have h := c.width_mul_rk (c.sys.prod p q)
    rw [rk_prod, mul_add, width_mul_rk, width_mul_rk, rk_cyl, rk_cyl, rk_cyl, mass_bip] at h
    linarith

end OAI.NumberTheory.Langlands.WireSys
