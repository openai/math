module

public import OAI.NumberTheory.Transcendence.MumfordTate.D.HeightSpec
import OAI.NumberTheory.Transcendence.Arith.Diophantine.Mahler
import OAI.NumberTheory.Transcendence.Arith.Exponent.First
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

/-!
# Irrationality exponents of periods

P1 `cor:D-irrationality`. Also Waldschmidt bound, and example of an
explicit nonperiod as in discussion in the paper.
-/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.D

open Arith

namespace HeightResults

variable {P : IntermediateField qbar ℂ} (h : HeightResults P)
include h

lemma mahler_lt_top (x : ℂ) (hx : IsAlgebraic P x) (d : ℕ) :
    mahlerExponent x d < ⊤ :=
  (h.integers Unit _ (fun _ ↦ hx)).mahlerExponent_lt_top d

lemma irr_lt_top (x : ℝ) (hx : IsAlgebraic P (x : ℂ)) :
    irrationalityExponent x < ⊤ := by
  rw [irrationalityExponent_eq_one_add]
  exact EReal.add_lt_top (EReal.coe_lt_top 1).ne (h.mahler_lt_top x hx 1).ne

private lemma not_liouville (x : ℝ) (hx : IsAlgebraic P (x : ℂ)) :
    ¬ Liouville x := by
  intro hl
  obtain ⟨w,hw,_⟩ := EReal.exists_between_coe_real (h.irr_lt_top x hx)
  exact hw.not_ge (le_irrationalityExponent (hl.liouvilleWith w))

theorem irrationality : IrrationalityResults P where
  finite x _ hx := ⟨_, (EReal.coe_toReal (h.irr_lt_top x hx).ne
    ((one_le_irrationalityExponent x).trans_lt' (EReal.bot_lt_coe 1)).ne').symm⟩
  not_U x hx := by
    rintro ⟨d,_,hd⟩
    exact (h.mahler_lt_top x hx d).ne hd
  power_lower x hx := by
    have hl := h.not_liouville x hx
    unfold Liouville at hl
    push Not at hl
    obtain ⟨n, hn⟩ := hl
    refine ⟨n+1, by positivity, fun p q hq hne ↦ ?_⟩
    have hq' : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
    refine (Real.rpow_lt_rpow_of_exponent_lt hq'
      (show -(n+1 : ℝ) < -n by linarith)).trans_le ?_
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast, ← one_div]
    exact hn p q (by omega) hne
  liouville := by
    intro ha
    have eq : liouvilleNumber 10 = (1 : ℝ) / 10 +
        ∑' n : ℕ, (1 : ℝ) / 10 ^ Nat.factorial (n + 1) := by
      simpa only [liouvilleNumber, Nat.factorial_zero, pow_one] using
        (LiouvilleNumber.summable (m := 10) (by norm_num)).tsum_eq_zero_add
    have hsum : IsAlgebraic P (liouvilleNumber 10 : ℂ) := by
      rw [eq, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      refine IsAlgebraic.add ?_ ha
      simpa only [map_div₀, map_one, map_ofNat] using
        isAlgebraic_algebraMap (A := ℂ) ((1 : P) / 10)
    exact h.not_liouville _ hsum (by
      simpa using liouville_liouvilleNumber (m := 10) (by decide))

end HeightResults

theorem KZIrrationality.assemblyStep : KZHeight → KZIrrationality :=
  HeightResults.irrationality

end OAI.NumberTheory.Transcendence.MumfordTate.D
