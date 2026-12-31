module

public import OAI.NumberTheory.Langlands.Crew
public import OAI.NumberTheory.Langlands.Ainf.Gauss
import OAI.NumberTheory.Langlands.LimitTest
import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Loss
import OAI.NumberTheory.Langlands.Ainf.GaussBasic

/-!
# Cost of coefficients

Tiny coefficients vanish on the tested band when depth is sufficient;
short coefficients act by units when width is sufficient.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy
open EN _root_.Filter
open scoped Ac _root_.Topology

namespace WChip

open Langlands
open MT Analysis.Langlands.Square

variable [Env] {G : Geo finiteKit} [Control G] [Split G]
variable {p : ℕ} [Fact p.Prime] {e : PosReal}
  (C : WChip G p .base (start p e))
  {T : Type} [Finite T] [AddCommGroup T] [PPow p T]


private lemma high_zero {n : ℕ} (hk : ∀ x : T, p ^ n • x = 0)
    {h d : ℝ} (hd : 0 < d) (hb : h * (p * (e : ℝ)) ≤ d)
    {z : AinfC p} (hz : Ainf.High d⁻¹ z (n + 1 : ℝ)) :
    C.actAt T h z = 0 := by
  obtain ⟨x, hx⟩ := WittVector.dvd_sub_sum z n
  rw [sub_eq_iff_eq_add] at hx
  rw [hx, map_add, map_mul, C.annihilates hk, zero_mul, zero_add, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [map_mul]
  refine mul_eq_zero_of_left ?_ _
  have hdig := (Ainf.high_iff_digit (inv_pos.mpr hd)).mp hz i
  have hf := C.teich_bot T (valid_flat _ _ h) (z.digit i)
  rw [C.val_flat, Mor.push_top] at hf
  apply (len_faithful _).rk_eq_zero.mp
  rw [Length.rk, hf, Length.sb_bot]
  filter_upwards with y hy
  by_cases hm : y.2 ∈ shell p (start p e)
  · apply hdig.mono
    rw [flat_apply _ hm, div_inv_eq_mul]
    have hi' : (i : ℝ) < n := by exact_mod_cast Finset.mem_range.mp hi
    calc
      _ ≤ d := by
        rcases le_total h 0 with hh|hh
        · simpa [max_eq_left hh] using hd.le
        rw [max_eq_right hh]
        exact (mul_le_mul_of_nonneg_left (price_mem p hm).2 hh).trans hb
      _ ≤ _ := le_mul_of_one_le_left hd.le (by linarith)
  · exact (hy (flat_outside h hm)).elim

end WChip

namespace Hodge.Crew

open ArithmeticGeometry.Langlands

variable [Env] {p : ℕ} [Fact p.Prime] {B : Blocks p} {t : Run} {J : ℕ} (C : Crew B t J)

private lemma laminated (n : ℕ) :
    WChip.Laminated (C.well.geo n) p (t.s n).b (t.UnitCell p n) where
  pos := (t.s n).b_pos
  killed x := by
    apply reelMod.injective
    rw [map_zero, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exists_pker := by
    have hb : 1 ≤ (t.s n).b := (t.s n).b_pos
    refine ⟨ReelDigit p 1, inferInstance, inferInstance, (Word.incl hb).toAddMonoidHom,
      Word.incl_injective hb, ?_, ?_⟩
    · intro y
      have he := Word.exact_incl_reduce hb (Nat.sub_le _ 1) (by omega) y
      rw [Word.reduce_eq_zero_iff_pow_mul_eq_zero, resChar_padic,
          show (t.s n).b - ((t.s n).b - 1) = 1 by omega, pow_one] at he
      rw [nsmul_eq_mul]
      exact he
    · rw [C.well.rates, C.well.rates]
      change logCard (ReelDigit p 1) / _ = logCard (t.UnitCell p n) / _ / _
      rw [logCard, Run.card_digit, pow_one, Run.log_unit, Run.film_R]
      have hp : (0 : ℝ) < (t.s n).b := by exact_mod_cast (t.s n).b_pos
      field_simp

namespace Station

variable {C} {w : ℕ → PosReal} (S : C.Station w)
variable [PatchTheorem] [UltraResults] [SortTheorem]

public lemma paint_zero {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hb : ∀ h : ℝ, ∀ᶠ n in t.u.f, (h * w n) * (p * (C.energy n : ℝ)) ≤ d n)
    (z : C.reel.Series (AinfC p))
    (hz : ∀ᶠ n in t.u.f, ∀ m, Ainf.High (d n)⁻¹ (z n m) ((t.s n).b + 1)) :
    S.paint z = 0 := by
  apply S.extR
  intro e
  rw [S.path_paint, map_zero, S.dab_apply]
  apply S.bay.S.W.mor_ext
  intro h
  rw [AF.map_zero]
  apply S.bay.map_lift_zero
  filter_upwards [hb h, hz] with n hb' hz'
  exact (C.well.chip n).high_zero (C.laminated n).killed (hd n) hb' (hz' (e n))

public lemma paint_unit
    (hb : ∀ h : ℝ, 0 < h → ∀ᶠ n in t.u.f, ((t.s n).b : ℝ) ≤ p * ((h * w n) * C.energy n))
    {ε : ℕ → ℝ} (hε : Tendsto ε t.u.f (𝓝 0))
    (z : C.reel.Series (AinfC p))
    (hz : ∀ᶠ n in t.u.f, ∀ m, Ainf.Low 1 (z n m) (ε n * (t.s n).b)) :
    IsUnit (S.paint z) := by
  apply S.bay.path_units
  intro e
  change IsUnit (S.path e _)
  rw [S.path_paint, S.dab_apply]
  apply S.bay.lift_unit
  intro h hh η hη
  have hs : Tendsto (fun n => 2 * ε n * p) t.u.f (𝓝 0) := by
    simpa using (hε.const_mul 2).mul_const (p : ℝ)
  filter_upwards [hz, hb h hh, hs.eventually_le_const hη] with n hz' hb' hs'
  have hp : (0 : ℝ) < (t.s n).b := by exact_mod_cast (t.s n).b_pos
  have hd := hp.trans_le hb'
  have low := (hz' (e n)).down (div_pos hp hd) ((div_le_one hd).mpr hb')
  have hx := (C.well.chip n).loss (mul_pos hh (w n).2) (C.laminated n) low
    MeasurableSet.univ
  rw [WChip.region_univ, Mor.push_top, ← mul_assoc 2,
    mul_div_cancel_right₀ _ hp.ne'] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right hs' (Length.sb_nonneg ..))

end Station
end Hodge.Crew
end OAI.NumberTheory.Langlands.WeightMonodromy
