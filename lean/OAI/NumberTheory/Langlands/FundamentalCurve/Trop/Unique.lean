module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.ManyUnits.Interpolation
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Normal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Price
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# A positive functional is determined by unit pencil values

By interpolation, the value at any system containing 1 is the supremum of values
at the unit pencils it contains. Principal values are read off via inversion.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

lemma prin_eq_sub (u : Rˣ) :
    prin k u = pair k (u : R) - pair k ((u⁻¹ : Rˣ) : R) := by
  rw [pair_unit, pair_unit, prin_inv, eq_sub_iff_add_eq]
  rw [add_sup, add_zero, add_neg_cancel, sup_comm]

namespace ManyUnits

variable {F G : Type*} [FunLike F (Trop k R) ℝ] [FunLike G (Trop k R) ℝ]
  [AddMonoidHomClass F (Trop k R) ℝ] [AddMonoidHomClass G (Trop k R) ℝ]
  [OrderHomClass F (Trop k R) ℝ] [OrderHomClass G (Trop k R) ℝ]

variable (h : ManyUnits k R)
include h

omit h in
lemma ratio_le {a b : ℝ} (d : ℕ) (H : ∀ n : ℕ, n • a ≤ (n + d) • b) : a ≤ b := by
  by_contra! ha
  obtain ⟨n, hn⟩ := exists_lt_nsmul (sub_pos.mpr ha) (d • b)
  apply (H n).not_gt
  rw [smul_sub, lt_sub_iff_add_lt] at hn
  simpa only [add_smul, add_comm] using hn

lemma term_le (a : F) (X : System k R) (hX : 1 ≤ X) (c : ℝ)
    (hc : ∀ u : Rˣ, System.pencil k (u : R) ≤ X → a (pair k (u : R)) ≤ c) :
    a X.term ≤ c := by
  obtain ⟨d, u, hu, hX⟩ := h.interpolation X hX
  apply ratio_le d
  intro n
  rw [← map_nsmul, ← X.term_pow]
  apply (OrderHomClass.monotone a
    (System.term_mono (hX n (Finset.range (n + d)) (by simp)))).trans
  rw [System.term_prod, map_sum]
  exact (Finset.sum_le_sum fun i _ => System.term_pencil (k := k) (u i : R) ▸
    hc (u i) (hu i)).trans (by simp)

lemma term_mono (a : F) (b : G)
    (hp : ∀ u, a (prin k u) = b (prin k u))
    (hu : ∀ u : Rˣ, a (pair k (u : R)) ≤ b (pair k (u : R)))
    (X : System k R) :
    a X.term ≤ b X.term := by
  obtain ⟨u, Y, hY, rfl⟩ := h.normalize X
  rw [System.term_mul, map_add, map_add, System.term_single, hp]
  gcongr
  exact h.term_le a Y hY _ fun v hv => (hu v).trans
    (System.term_pencil (k := k) (v : R) ▸ OrderHomClass.monotone b (System.term_mono hv))

lemma price_mono (a b : Price k R)
    (hu : ∀ u : Rˣ, a (pair k (u : R)) ≤ b (pair k (u : R)))
    (X : System k R) :
    a X.term ≤ b X.term :=
  h.term_mono a b (fun u => by simp) hu X

lemma unique (a : F) (b : G)
    (hu : ∀ u : Rˣ, a (pair k (u : R)) = b (pair k (u : R)))
    (D : Trop k R) :
    a D = b D := by
  have hp (u) : a (prin k u) = b (prin k u) := by
    rw [prin_eq_sub, map_sub, map_sub, hu, hu]
  have eq (X) := le_antisymm (h.term_mono a b hp (fun u => (hu u).le) X)
    (h.term_mono b a (fun u => (hp u).symm) (fun u => (hu u).ge) X)
  obtain ⟨n, hn, X, Y, e⟩ := D.exists_scaled
  apply nsmul_right_injective hn.ne'
  dsimp only
  rw [← map_nsmul, ← map_nsmul, e, map_sub, map_sub, eq, eq]

end ManyUnits
end OAI.NumberTheory.Langlands.FundamentalCurve.Trop
