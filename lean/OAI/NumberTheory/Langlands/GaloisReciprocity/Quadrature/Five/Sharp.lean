module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Edges
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Five.Stamp
import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Five.Low

/-!
# Sparse counts are optimal

As in P8, a family for each size using u=(2+i)/(2-i),
exponents given by powers of two. The nonzero differences
don't repeat, so there is a unique lowest valuation term in
the Laurent determinant. `Five.minor` implements the valuation
check by mod (2+i).
-/

@[expose] public section

noncomputable section

open Function
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature

namespace Five

def power {s : ℕ} (j : Fin s) : ℕ :=
  2 ^ (j.val + 1)

def family (s : ℕ) (j : Fin s) : Circle := u ^ power j

variable {s : ℕ}

private theorem power_pos (i : Fin s) : 0 < power i := by unfold power; positivity

private theorem power_jump {i j : Fin s} (lt : i < j) :
    2 * power i ≤ power j := by
  unfold power
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ lt)

private theorem mono : StrictMono (@power s) := by
  intro i j h
  have := power_jump h
  have := power_pos i
  omega

theorem family_injective : Injective (family s) := by
  intro i j h
  have h' : u ^ (power i : ℤ) = u ^ (power j : ℤ) := by simpa [family] using h
  exact mono.injective (by exact_mod_cast distinct h')


theorem family_weil (H : ℕ) (h : 2 ^ s ≤ H) (j : Fin s) :
    WeilAt H (family s j) :=
  weil_pow _ _ ((Nat.pow_le_pow_right (by decide : 0 < 2) j.isLt).trans h)

private theorem unique {i j k l : Fin s}
    (hne : i ≠ j)
    (h : (power i:ℤ) - power j = (power k:ℤ) - power l) :
    i = k ∧ j = l := by
  have ordered {i j k l : Fin s}
      (h : (power i:ℤ) - power j = (power k:ℤ) - power l)
      (ji : j < i) : i = k ∧ j = l := by
    have lk : l < k := mono.lt_iff_lt.mp (by have := mono ji; omega)
    rcases lt_trichotomy i k with lt | rfl | lt
    · have := power_jump lt
      have := power_jump lk
      have := power_pos j
      omega
    · exact ⟨rfl,mono.injective (by omega)⟩
    · have := power_jump lt
      have := power_jump ji
      have := power_pos l
      omega
  rcases lt_or_gt_of_ne hne with lt|lt
  · exact (ordered (by omega) lt).symm
  · exact ordered h lt

private def gap (p : Fin s × Fin s) : ℤ := (power p.1:ℤ) - power p.2

private theorem family_ratio (p : Fin s × Fin s) :
    Edges.ratio (family s) p = u ^ gap p := by
  simp [Edges.ratio,family,gap,zpow_sub,div_eq_mul_inv]

variable {N : ℕ} {w : Fin N → ℝ} {m : Fin N → ℤ}

theorem sharp_edges (hn : w ≠ 0) (hm : Injective m)
    {E : Edges (Fin s)} (hk : E.Kills (family s) w m) :
    E.points.card + 1 ≤ N := by
  classical
  by_contra! bad
  have le : Fintype.card (Fin N) ≤ Fintype.card ↥E.points := by simpa using Nat.le_of_lt_succ bad
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  let a (i : Fin N) := gap (f i).val
  have ha : Injective a := by
    intro i j eq
    obtain ⟨e,d⟩ := unique (E.ne (f i).property) eq
    exact f.injective (Subtype.ext (Prod.ext e d))
  have inj : Injective (table a m).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (minor ha hm)))
  let v (i) := (w i : ℂ)
  have dead : (table a m).mulVec v = 0 := by
    funext i
    have eq := hk _ (f i).property
    rw [family_ratio] at eq
    change ∑ j, (u:ℂ) ^ (a i * m j) * v j = 0
    simp only [zpow_mul]
    rw [← eq]
    exact Finset.sum_congr rfl fun j _ => by rw [Circle.coe_zpow]; exact mul_comm ..
  have z : v = 0 := inj (by rw [dead,Matrix.mulVec_zero])
  exact hn (funext fun i => Complex.ofReal_eq_zero.mp (congrFun z i))

theorem sharp_target (hn : w ≠ 0) (hm : Injective m) {i : Fin s}
    (hk : Selects w m (family s) i) :
    2 * (s-1) + 1 ≤ N := by
  simpa only [Edges.single_card,Fintype.card_fin] using
    sharp_edges hn hm (Edges.kills_single.mpr hk)

theorem sharp_common (hn : w ≠ 0) (hm : Injective m)
    (hk : ∀ i, Selects w m (family s) i) :
    s * (s-1) + 1 ≤ N := by
  simpa only [Edges.full_card,Fintype.card_fin] using
    sharp_edges hn hm (Edges.kills_full.mpr hk)

end Five

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
