module

public import OAI.NumberTheory.Langlands.GradingBasic
import Mathlib.Tactic.Linarith

/-!
# Rectangles

A compatible cut family has constant rank. Compare many periods of two widths.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GradeSys

variable (S : GradeSys)

theorem rect_top : S.Rect (fun _ => ⊤) := fun _ _ _ h => S.layer_top h

theorem rect_bot : S.Rect (fun _ => ⊥) := fun _ _ _ h => S.layer_bot h

namespace Rect

variable {S} {c : ∀ w, S.win w} (hc : S.Rect c)
include hc

private theorem cum_nat {w v : PosReal} (n : ℕ) (h : n * v.val ≤ w) :
    S.cum (c w) (n * v.val) = n * v.val * rk (c v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at h ⊢
    have hf : Fits w (n * v.val) v :=
      ⟨mul_nonneg (Nat.cast_nonneg _) v.property.le, h⟩
    have he := S.len_layer_eq hf (c w)
    rw [hc hf, ih hf.start_lt.le] at he
    linarith only [he]

private theorem rk_le (v w : PosReal) : rk (c v) ≤ rk (c w) := by
  by_contra! h
  have hd : 0 < w.val * (rk (c v) - rk (c w)) := mul_pos w.property (sub_pos.mpr h)
  obtain ⟨n, hn⟩ := exists_nat_gt ((v.val * rk (c v)) / (w.val * (rk (c v) - rk (c w))))
  have hn' : 0 < (n : ℝ) := (div_nonneg (mul_nonneg v.property.le (rk_nonneg _)) hd.le).trans_lt hn
  let z : PosReal := ⟨n * w.val, mul_pos hn' w.property⟩
  let m := ⌊z.val / v.val⌋₊
  have hv : m * v.val ≤ z.val := (le_div_iff₀ v.property).mp
    (Nat.floor_le (div_nonneg z.property.le v.property.le))
  have hv' : z.val < ((m : ℝ) + 1) * v.val :=
    (div_lt_iff₀ v.property).mp (Nat.lt_floor_add_one _)
  have hle : S.cum (c z) (m * v.val) ≤ S.cum (c z) (n * w.val) :=
    S.cum_mono _ hv
  rw [hc.cum_nat m hv, hc.cum_nat n le_rfl] at hle
  change (n : ℝ) * w.val < _ at hv'
  linarith only [hle, mul_le_mul_of_nonneg_right hv'.le (rk_nonneg (c v)),
    (div_lt_iff₀ hd).mp hn]

theorem rk_eq (w v : PosReal) : rk (c w) = rk (c v) :=
  le_antisymm (hc.rk_le w v) (hc.rk_le v w)

theorem cum_eq {w : PosReal} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ w) :
    S.cum (c w) t = t * rk (c w) := by
  rcases ht.eq_or_lt with rfl|ht
  · simp
  let v : PosReal := ⟨t, ht⟩
  change S.cum (c w) v = _
  rw [← S.len_layer_start ht', hc (Fits.start ht'), hc.rk_eq v w]

end Rect
end OAI.NumberTheory.Langlands.GradeSys
