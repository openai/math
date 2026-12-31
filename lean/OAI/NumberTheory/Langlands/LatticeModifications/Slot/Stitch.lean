module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Swatch
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slot.Transfer

/-!
# Stitch estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open ArithmeticShtukas


open scoped Ac

variable {N : Ac} [Tensor N] {S : WireSys N} {X Y W : N}

lemma rk_stitch [S.Independent] {a b : S.pred W} (hab : a ≤ b) (x : S.pred X) :
    rk (stitch a b x) - rk (S.ten.lcyl X a) = rk x * (rk b - rk a) := by
  rw [stitch, strip, rk_grCut_sub (S.ten.lcyl_mono X hab)]
  change rk (S.ten.rect x b) - rk (S.ten.rect x a) = _
  rw [S.rk_rect, S.rk_rect, mul_sub]

lemma stitch_mono (a b : S.pred W) : Monotone (stitch (X := X) a b) :=
  fun _ _ h => grCut_mono le_rfl le_rfl (S.ten.cyl_mono _ h)

lemma gap_stitch [S.Independent] {a b : S.pred W} (hab : a ≤ b) (x y : S.pred X) :
    gap (stitch a b x) (stitch a b y) ≤ gap x y * (rk b - rk a) := by
  have h : rk (stitch a b (x ⊓ y)) ≤ rk (stitch a b x ⊓ stitch a b y) :=
    rk_mono (le_inf (stitch_mono _ _ inf_le_left) (stitch_mono _ _ inf_le_right))
  unfold gap
  linarith [rk_stitch hab x, rk_stitch hab (x ⊓ y)]

lemma dist_stitch [S.Independent] {a b : S.pred W} (hab : a ≤ b) (x y : S.pred X) :
    rdist (stitch a b x) (stitch a b y) ≤ dist x y * (rk b - rk a) := by
  rw [dist_eq_rdist, rdist, rdist, add_mul]
  exact add_le_add (gap_stitch hab ..) (gap_stitch hab ..)

lemma gap_low_stitch [S.Independent] {a b : S.pred W} (hab : a ≤ b) (x : S.pred X) :
    gap (stitch a b x) (S.ten.lcyl X a) = rk x * (rk b - rk a) := by
  have : S.ten.lcyl X a ≤ stitch a b x := le_grCut
  rw [gap, inf_eq_right.mpr this, rk_stitch hab]

theorem Patch.strip {u : S.pred ((X ⊗ₒ Y) ⊗ₒ W)} (hu : Patch u)
    (a b : S.pred W) : Patch (strip a b u) :=
  .sup (.inf hu (.lcyl _)) (.lcyl _)

theorem Swatch.stitch {x : S.pred (X ⊗ₒ Y)} (hx : Swatch x)
    (a b : S.pred W) : Patch (stitch a b x) :=
  (Patch.cyl hx).strip ..

open Finset

theorem Patch.inf_finset {p : ℕ → S.pred ((X ⊗ₒ Y) ⊗ₒ W)} (hp : ∀ i, Patch (p i))
    (s : Finset ℕ) : Patch (s.inf p) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [inf_empty, ← S.ten.lcyl_top]
    exact .lcyl _
  | insert i s _ ih =>
    rw [inf_insert]
    exact .inf (hp i) ih

theorem rk_stitched [S.Independent] (s : Finset ℕ) (a : ℕ → S.pred W)
    (ha : s.inf a = ⊥) (x : ℕ → S.pred X) :
    rk (s.inf fun i => stitch (a i) ⊤ (x i)) ≤
      ∑ i ∈ s, rk (x i) * (rk (⊤ : S.pred W) - rk (a i)) := by
  let p i := stitch (a i) ⊤ (x i)
  let u := s.inf p
  let q i := S.ten.lcyl X (a i)
  have eq (t : Finset ℕ) : t.inf q = S.ten.lcyl X (t.inf a) := by
    induction t using Finset.induction_on with
    | empty => rw [inf_empty, inf_empty, S.ten.lcyl_top]
    | insert i t _ ih => rw [inf_insert, inf_insert, S.ten.lcyl_inf, ih]
  have g : rk u = gap u (s.inf q) := by
    rw [eq, ha, S.ten.lcyl_bot, gap, inf_bot_eq, RankPP.rk_bot, sub_zero]
  refine g.le.trans ((Slot.gap_finset_inf u s q).trans (sum_le_sum fun i hi => ?_))
  have le : u ≤ p i := inf_le hi
  exact (gap_mono_left le _).trans (gap_low_stitch le_top _).le

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
