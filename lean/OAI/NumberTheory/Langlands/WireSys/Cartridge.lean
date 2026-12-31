module
public import OAI.NumberTheory.Langlands.WireSys.WireBasic
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.RankPP.RankExchange
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Recovery modulo a pylon

Wire formulas used in interpolation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] (S : WireSys C) {A B W : C}

/-- Join of cylinders. -/
def pylon (p : S.pred A) (x : S.pred B) : S.pred (A ⊗ₒ B) :=
  S.ten.cyl B p ⊔ S.ten.lcyl A x

/-- Recover the fiber modulo a denominator through an auxiliary tape of matching size. -/
def pick (q : Mor W A) (p : S.pred A) (K : S.pred (A ⊗ₒ B)) :
    S.pred (W ⊗ₒ B) :=
  S.pre (q ▷ₐ B) (K ⊔ S.ten.cyl B p)

structure Needle (q : Mor W A) (p : S.pred A) : Prop where
  mass : S.mass W = S.mass A - rk p
  full : S.map q ⊤ ⊔ p = ⊤

variable [S.Independent]

theorem rk_pylon (p : S.pred A) (x : S.pred B) :
    rk (S.pylon p x) = rk p * S.mass B + (S.mass A - rk p) * rk x := by
  rw [pylon, eq_sub_iff_add_eq.mpr (rk_sup_add_rk_inf _ _)]
  have h := S.rk_rect p x
  unfold TensorPP.rect at h
  rw [S.rk_cyl, S.rk_lcyl, h]; ring

theorem gap_pylon (p : S.pred A) (x y : S.pred B) :
    gap (S.pylon p x) (S.pylon p y) = (S.mass A - rk p) * gap x y := by
  have e : S.pylon p x ⊔ S.pylon p y = S.pylon p (x ⊔ y) := by
    simp only [pylon, TensorPP.lcyl_sup, sup_sup_sup_comm _ _ (S.ten.cyl B p), sup_idem]
  rw [gap_eq, gap_eq, e, rk_pylon, rk_pylon]
  ring

variable {S} {p : S.pred A} {q : Mor W A}

omit [S.Independent] in
theorem Needle.fiber (h : S.Needle q p) {x} (hx : S.ten.cyl B p ≤ x) :
    rk (S.pre (q ▷ₐ B) x) = rk x - rk p * S.mass B := by
  have ht : S.map (q ▷ₐ B) ⊤ ⊔ x = ⊤ := by
    apply top_unique
    refine le_trans ?_ (sup_le_sup le_rfl hx)
    simpa only [TensorPP.cyl_top, TensorPP.cyl_sup, TensorPP.cyl_map] using
      congrArg (S.ten.cyl B) h.full.symm |>.le
  have e := S.rk_exchange (q ▷ₐ B) ⊤ x
  rw [top_inf_eq, ht, S.rk_top, S.rk_top, S.mass_tensor, S.mass_tensor, h.mass] at e
  linarith

theorem Needle.pre_pylon (h : S.Needle q p) (x : S.pred B) :
    S.pre (q ▷ₐ B) (S.pylon p x) = S.ten.lcyl W x := by
  symm
  apply eq_of_le_of_rk_ge
  · exact (S.gc _).le_u_l _ |>.trans ((S.gc _).monotone_u
      ((S.ten.lcyl_nat q x).trans le_sup_right))
  rw [S.rk_lcyl, h.fiber (x := S.pylon p x) le_sup_left, rk_pylon, h.mass]
  linarith

omit [S.Independent] in
theorem Needle.rk_pick (h : S.Needle q p) (K : S.pred (A ⊗ₒ B)) :
    rk (S.pick q p K) = gap K (S.ten.cyl B p) := by
  rw [pick, h.fiber le_sup_right, gap_eq, S.rk_cyl]

theorem Needle.gap_pick (h : S.Needle q p) (K : S.pred (A ⊗ₒ B)) (x : S.pred B) :
    gap (S.pick q p K) (S.ten.lcyl W x) = gap K (S.pylon p x) := by
  have le : S.ten.cyl B p ≤ S.pylon p x := le_sup_left
  rw [← h.pre_pylon, pick, gap, ← (S.gc _).u_inf, h.fiber le_sup_right,
    h.fiber (le_inf le_sup_right le), sub_sub_sub_cancel_right, ← gap,
    gap_eq, gap_eq, sup_assoc, sup_eq_right.mpr le]

end OAI.NumberTheory.Langlands.WireSys
