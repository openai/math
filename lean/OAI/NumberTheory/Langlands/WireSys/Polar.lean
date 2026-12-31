module

public import OAI.NumberTheory.Langlands.WireSys.Discrepancy
import OAI.NumberTheory.Langlands.WireSys.Orthogonal
import OAI.NumberTheory.Langlands.WireSys.Estimates
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Polarization into semiflat cuts

In a family of cuts admitting repeated polarization (archiving both
AND and OR of a cloned cut, with the predicted ranks), every cut is
semiflat even against completely arbitrary adversarial tests.

We include the finite squared discrepancy estimate. At AND/OR children
the average discrepancy with a fixed test is at least the parent discrepancy,
by supermodularity. But if the parent has density x, the polarization
**decrease** in potential x(1−x) is x²(1−x)², enough to pay for the squared
positive part of the parent discrepancy (in normalized units). Thus
n times that square is bounded by the potential.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac
variable {C : Ac} [Tensor C] (W : WireSys C) {A B : C}

/-- A system of cuts closed under polarizing clones, with predicted rank. -/
structure Polar (P : ∀ {A : C}, W.pred A → Prop) : Prop where
  both {A : C} (p : W.pred A) : P p → P (W.ten.rect p p)
  either {A : C} (p : W.pred A) : P p → P (W.ten.cyl A p ⊔ W.ten.lcyl A p)
  rank {A : C} (p : W.pred A) : P p → rk (W.ten.rect p p) = rk p * rk p

namespace Polar

private theorem edge (p : W.pred A) (q : W.pred B) :
    max (W.discrepancy p q) 0 * W.mass B ≤
      W.mass A * rk q * (W.mass B - rk q) := by
  have h₁ : rk (W.ten.rect p q) ≤ rk p * W.mass B :=
    (rk_mono inf_le_left).trans_eq (W.rk_cyl B p)
  have h₂ : rk (W.ten.rect p q) ≤ W.mass A * rk q :=
    (rk_mono inf_le_right).trans_eq (W.rk_lcyl A q)
  have hq := W.rk_nonneg q
  have hg := sub_nonneg.mpr (W.rk_le_mass q)
  rcases le_total 0 (W.discrepancy p q) with h|h
  · rw [max_eq_left h, discrepancy]
    linarith only [mul_le_mul_of_nonneg_right h₁ hq,
      mul_le_mul_of_nonneg_right h₂ hg]
  · rw [max_eq_right h, zero_mul]
    exact mul_nonneg (mul_nonneg (W.mass_nonneg A) hq) hg

private theorem square {M d x y : ℝ} (hM : 0 ≤ M)
    (h : d * M + d * M ≤ x + y) :
    2 * M^2 * max d 0^2 ≤ max x 0^2 + max y 0^2 := by
  have e : 0 ≤ max d 0 * M := mul_nonneg (le_max_right ..) hM
  have le : 2 * (max d 0 * M) ≤ max x 0 + max y 0 := by
    rcases max_choice d 0 with hd|hd
    · rw [hd, two_mul]
      exact h.trans (add_le_add (le_max_left ..) (le_max_left ..))
    rw [hd, zero_mul, mul_zero]
    exact add_nonneg (le_max_right ..) (le_max_right ..)
  nlinarith only [le, e, sq_nonneg (max x 0 - max y 0)]

private theorem budget {X M p d x y z n : ℝ} (hn : 0 ≤ n) (hM : 0 < M)
    (h : d * M + d * M ≤ x + y)
    (he : max d 0 * M ≤ X * p * (M - p))
    (hx : n * max x 0^2 ≤ X^2 * (p*p) * (M*M - p*p))
    (hy : n * max y 0^2 ≤ X^2 * z * (M*M - z))
    (hz : z + p*p = p*M + M*p) :
    (n+1) * max d 0^2 ≤ X^2 * p * (M-p) := by
  rw [show z = p*M + M*p - p*p by linarith] at hy
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hM)
  have he' := pow_le_pow_left₀ (mul_nonneg (le_max_right ..) hM.le) he 2
  have sq := mul_le_mul_of_nonneg_left (square hM.le h) hn
  linarith only [he', sq, hx, hy]

variable {W} {P : ∀ {A}, W.pred A → Prop}

theorem estimate (h : W.Polar P) (p : W.pred A) (n : ℕ) {q : W.pred B} (hq : P q) :
    (n : ℝ) * max (W.discrepancy p q) 0^2 ≤ W.mass A^2 * rk q * (W.mass B - rk q) := by
  have nn {B} (q : W.pred B) : 0 ≤ W.mass A^2 * rk q * (W.mass B - rk q) := mul_nonneg
    (mul_nonneg (sq_nonneg _) (W.rk_nonneg q)) (sub_nonneg.mpr (W.rk_le_mass q))
  induction n generalizing B with
  | zero => simpa using nn q
  | succ n ih =>
    by_cases hb : 0 < W.mass B
    · have hx := ih (h.both q hq)
      have hy := ih (h.either q hq)
      have tz := rk_sup_add_rk_inf (W.ten.cyl B q) (W.ten.lcyl B q)
      have tz' := h.rank q hq
      unfold TensorPP.rect at tz'
      rw [W.rk_cyl, W.rk_lcyl, tz'] at tz
      rw [h.rank q hq, W.mass_tensor] at hx
      rw [W.mass_tensor] at hy
      have t := W.discrepancy_inf_sup p (W.ten.cyl B q) (W.ten.lcyl B q)
      rw [W.discrepancy_cyl, W.discrepancy_lcyl] at t
      rw [Nat.cast_succ]
      exact budget (Nat.cast_nonneg _) hb t (edge W p q) hx hy tz
    · have le := W.discrepancy_le p q
      rw [max_eq_right (le.trans (mul_nonpos_of_nonneg_of_nonpos (W.rk_nonneg p) (not_lt.mp hb)))]
      simpa using nn q

theorem semiflat (h : W.Polar P) {q : W.pred B} (hq : P q) : W.Semiflat q := by
  intro A p
  by_contra! bad
  obtain ⟨n,hn⟩ := exists_nat_gt
    (W.mass A^2 * rk q * (W.mass B - rk q) / max (W.discrepancy p q) 0^2)
  exact (h.estimate p n hq).not_gt
    ((div_lt_iff₀ (sq_pos_of_pos (bad.trans_le (le_max_left ..)))).mp hn)

end Polar
end OAI.NumberTheory.Langlands.WireSys
