module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Cylinder
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.ScopeGraph
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Rank and nullity of arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope

open scoped Ac

variable {C : Ac.{0}} [Tensor C] (S : Scope C) {X Y Z : C}

theorem rank_nonneg (f : S.A X Y) : 0 ≤ S.rank f := (len _).rk_nonneg (S.val f)

theorem rk_eq_zero (p : S.Cut X) : rk p = 0 ↔ p = ⊥ :=
  (len_faithful S.D).sb_eq_zero (S := S.sub p)

theorem rank_amp (f : S.A X Y) (Z : C) :
    S.rank (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z) (f ▷ₐ S.i Z)
      = S.rank f * S.sys.mass Z := by
  rw [S.rank_eq, S.rank_eq, ← S.sys.rk_cyl]
  erw [S.cyl_push, S.sys.ten.cyl_top]

def null (f : S.A X Y) : S.Cut X := (S.val f).ker

theorem push_add_null (f : S.A X Y) (p : S.Cut X) :
    rk (S.push f p) + rk (p ⊓ S.null f) = rk p :=
  (len S.D).sb_push_add (S.val f) (S.sub p)

theorem rank_add_null (f : S.A X Y) :
    S.rank f + rk (S.null f) = S.sys.mass X := by
  have h := S.push_add_null f ⊤
  rw [← S.rank_eq, top_inf_eq] at h
  exact h

theorem null_le (f : S.A X Y) (g : S.A Y Z) :
    S.null f ≤ S.null (f ≫ₐ g) := by
  change (S.val f).ker ≤ (S.val f ≫ₐ S.val g).ker
  rw [Mor.ker_seq, ← Mor.push_le_iff, Mor.push_ker]
  exact bot_le

theorem cut_eq_of_rk {p q : S.Cut X} (h : p ≤ q) (k : rk p = rk q) : p = q :=
  (len_faithful S.D).sb_eq (S := S.sub p) (T := S.sub q) h k

theorem cancel {U : C} {f : S.A X Y} {g : S.A Y Z} (u : S.A U X)
    (h : S.rank (f ≫ₐ g) = S.rank f) :
    u ≫ₐ f ≫ₐ g = 0 → u ≫ₐ f = 0 := by
  have he := S.cut_eq_of_rk (S.null_le f g) (by
    rw [← add_right_inj (S.rank f), S.rank_add_null, ← h, S.rank_add_null])
  change S.val u ≫ₐ _ = 0 → S.val u ≫ₐ S.val f = 0
  erw [← Mor.range_le_ker_iff, ← Mor.range_le_ker_iff]
  change (S.val u).range ≤ S.sub (S.null (f ≫ₐ g)) →
    (S.val u).range ≤ S.sub (S.null f)
  rw [he]
  exact id

theorem le_null (f : S.A X Y) (p : S.Cut X) :
    p ≤ S.null f ↔ S.push f p = ⊥ := by
  change S.sub p ≤ (S.val f).ker ↔ (S.val f).push (S.sub p) = ⊥
  rw [← Mor.pull_bot, ← Mor.push_le_iff, le_bot_iff]

theorem cyl_null (f : S.A X Y) (Z : C) :
    S.sys.ten.cyl Z (S.null f) =
      S.null (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z) (f ▷ₐ S.i Z) := by
  apply S.cut_eq_of_rk
  · rw [S.le_null]
    exact (S.cyl_push ..).symm.trans
      ((congrArg (S.sys.ten.cyl Z) ((S.le_null f _).mp le_rfl)).trans
        (S.sys.ten.cyl_bot ..))
  rw [S.sys.rk_cyl]
  have h := S.rank_add_null (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z) (f ▷ₐ S.i Z)
  rw [S.rank_amp, S.sys.mass_tensor, ← S.rank_add_null f, add_mul] at h
  exact (add_left_cancel h).symm

theorem full_lift (f : S.A X Y) (g : S.A X Z)
    (r : rk (S.push f (S.null g)) = rk (S.null g)) :
    S.rank (Y := bip Y Z) (bip.lift f g) = S.sys.mass X := by
  have v : S.null (Y := bip Y Z) (bip.lift f g) ≤ S.null g ⊓ S.null f := by
    exact le_inf
      (by simpa only [bip.lift_snd] using S.null_le (bip.lift f g) bip.snd)
      (by simpa only [bip.lift_fst] using S.null_le (bip.lift f g) bip.fst)
  have h := S.push_add_null f (S.null g)
  rw [r, add_eq_left, S.rk_eq_zero] at h
  rw [h, le_bot_iff] at v
  have hv := (S.rk_eq_zero _).mpr v
  exact (add_zero _).symm.trans (hv ▸ S.rank_add_null (bip.lift f g))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
