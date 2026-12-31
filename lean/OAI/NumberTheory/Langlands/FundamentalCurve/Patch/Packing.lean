module

public import OAI.NumberTheory.Langlands.TimeGroup
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-! Packing translates on an orbit. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Patch

variable (d : ℝ)

/-- Number of translates. -/
def count : ℕ := ⌊d * 125⌋₊

theorem count_bound (hd : 0.5 ≤ d) : d*60 < count d * (0.55 : ℝ) := by
  unfold count
  linarith [Nat.lt_floor_add_one (d * 125)]

variable {d}
variable (G : Type) [Group G] {X : Type} [MulAction (TimeGroup G) X]

/-- Spaced translates. -/
def pack (i : Fin (count d)) (x : X) :=
  ((Multiplicative.ofAdd (i.val * 0.007 : ℝ), 1) : TimeGroup G) • x

private theorem pack_ne (hd : 0.5 ≤ d) (x : X)
    (hst : ∀ z : TimeGroup G, z • x = x → 0 < z.1.toAdd → d ≤ z.1.toAdd)
    {i j : Fin (count d)} (h : i < j)
    {a b : TimeGroup G} (ha : |a.1.toAdd| ≤ 0.003) (hb : |b.1.toAdd| ≤ 0.003) :
    a • pack G i x ≠ b • pack G j x := by
  rw [pack, pack, ← mul_smul, ← mul_smul]
  intro e
  have ht := hst _ (show (_⁻¹ * _) • x = x from
    (mul_smul ..).trans (inv_smul_eq_iff.mpr e.symm))
  simp only [Prod.fst_mul, Prod.fst_inv, toAdd_mul, toAdd_inv,
    toAdd_ofAdd] at ht
  rw [abs_le] at ha hb
  have hij : (i.val : ℝ) + 1 ≤ j.val := by
    exact_mod_cast (show i.val + 1 ≤ j.val from h)
  have hj : (j.val : ℝ) + 1 ≤ d * 125 :=
    (by exact_mod_cast (show j.val + 1 ≤ count d from j.isLt) :
      (j.val : ℝ) + 1 ≤ count d).trans (Nat.floor_le (by linarith))
  linarith [ht (by linarith), Nat.cast_nonneg (α := ℝ) i.val]

theorem pack_inj (hd : 0.5 ≤ d) (x : X)
    (hst : ∀ z : TimeGroup G, z • x = x → 0 < z.1.toAdd → d ≤ z.1.toAdd)
    {i j : Fin (count d)}
    {a b : TimeGroup G} (ha : |a.1.toAdd| ≤ 0.003) (hb : |b.1.toAdd| ≤ 0.003)
    (h : a • pack G i x = b • pack G j x) :
    i = j :=
  le_antisymm
    (not_lt.mp fun e => pack_ne G hd x hst e hb ha h.symm)
    (not_lt.mp fun e => pack_ne G hd x hst e ha hb h)

end OAI.NumberTheory.Langlands.FundamentalCurve.Patch
