module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Trait.ClipTag

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.ReedPen
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.Kite
public import OAI.NumberTheory.Langlands.AG.SurchargeTest
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Shaft
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Shear

/-! # Mosaic kite -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open AG Space
variable {R : Roster} {S : Shape R} (c : S.Center) (T : Trait S) (n : ℕ+) {l : ℕ}

def harrier (hl : 0 < (l : ℕ∞)) : Kite S c.a.Cells l where
  base := c.seed hl
  F := c.blaze T n l hl

lemma harrier_above {m : ℕ}
    (hl : 0 < (l : ℕ∞)) (hm : 0 < (m : ℕ∞))
    (sz : R.p^(n : ℕ) + 1 ≤ l) (g : l ≤ m) :
    (c.harrier T n hm).Above (c.harrier T n hl) g :=
  fun i => QC.Sec.ext fun _ x => congrArg (core.proj R.p _).hom
    (c.ink_lower T n sz (by exact_mod_cast g) x.1 x.2 i)

variable [IdealTestAPI R.k R.p] (hT : T.Clips n)
include hT
lemma harrier_good
    (hl : 0 < (l : ℕ∞)) (sz : R.p^(n : ℕ) + 1 ≤ l)
    (ha : IsAffine (Kite.air T l).arr) :
    (c.harrier T n hl).Good T n where
  level := by exact_mod_cast hl
  clip := rfl
  flam := rfl
  clean := c.seed_clean hl (Nat.lt_of_lt_of_le
    (Nat.succ_lt_succ (pow_pos (Fact.out : R.p.Prime).pos _)) sz)
  keeps := c.seed_keeps hl
  surcharge := (c.pen_stoop sz hT ha hl).1
  ramp := (c.pen_stoop sz hT ha hl).2

lemma harrier_strong
    (hl : 0 < (l : ℕ∞)) (sz : R.p^(n : ℕ) + 1 ≤ l)
    (ha : ∀ j ≥ l, IsAffine (Kite.air T j).arr) :
    (c.harrier T n hl).Strong T n where
  toGood := c.harrier_good T n hT hl sz (ha l le_rfl)
  lift {j} g :=
    have hj : 0 < (j : ℕ∞) := hl.trans_le (by exact_mod_cast g)
    ⟨_, c.harrier_good T n hT hj (sz.trans g) (ha j g), c.harrier_above T n hl hj sz g⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
