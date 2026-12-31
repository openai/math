module

public import OAI.NumberTheory.Langlands.LocalWeil.Degree
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sharp.Pitch
import OAI.NumberTheory.Langlands.WeightMonodromy.Sharp.Burr
import OAI.NumberTheory.Langlands.FiniteFrob

/-!
# The phase from tame inertia
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sharp

noncomputable section

open Filter Topology WeilDegree LocalWeil

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n m : ℕ}

private lemma slide [NeZero n] (h : Modulus n m) (hq : resCard K = 3)
    (hp : ¬ (resChar K).val ∣ m)
    (g : LocalWeil K) (x : AlgClosure K) (hx : x ^ m = 1) (i : ZMod n) :
    pitched (toGalois K g x) i = pitched x (i + (deg g : ZMod n)) := by
  have pos (w : LocalWeil K) (hw : 0 ≤ deg w)
      (z : AlgClosure K) (hz : z ^ m = 1) (j : ZMod n) :
      pitched (toGalois K w z) j = pitched z (j + (deg w : ZMod n)) := by
    have hb : z ^ (3 ^ n : ℕ) = z := by
      apply back (Nat.succ_le_of_lt (by positivity))
      obtain ⟨d, hd⟩ := h.dvd
      rw [hd, pow_mul, hz, one_pow]
    have ed := (Int.toNat_of_nonneg hw).symm
    rw [act hq w _ ed hp hz, ← pitched_add hb, ← Int.cast_natCast, ← ed]
  rcases le_total 0 (deg g) with hd | hd
  · exact pos g hd x hx i
  have hg : (toGalois K g x) ^ m = 1 := by rw [← map_pow, hx, map_one]
  simpa using (pos g⁻¹ (by simpa) _ hg (i + (deg g : ZMod n))).symm

lemma phase (h : Modulus n m) (hq : resCard K = 3) (hc : (resChar K).val = 3) :
    ∃ r : Phase (AlgClosure K) (LocalWeil K) n m, ∃ g, deg g = 0 ∧ r.c g 0 ≠ 1 := by
  have : NeZero n := ⟨h.pos.ne'⟩
  have hp : ¬ (resChar K).val ∣ m := by
    rw [hc]
    intro hd
    have h₁ := hd.trans h.dvd
    have h₂ : 3 ∣ 3 ^ n := dvd_pow_self _ h.pos.ne'
    have h₃ : 0 < 3 ^ n := by positivity
    omega
  have hp' : ¬ (resChar K).val ∣ 2 * m := by
    rw [(resChar K).property.dvd_mul, not_or]
    exact ⟨by rw [hc]; decide, hp⟩
  obtain ⟨y, hy, hpow, hf, g, hd, hg⟩ := exists_tame hq h.large hp'
  let t (w) := toGalois K w y / y
  have ht (w) : t w ^ m = 1 := by
    dsimp only [t]
    rw [div_pow, ← map_pow, hpow, div_self (pow_ne_zero _ hy)]
  refine ⟨⟨fun w i => pitched (t w) i, ?_, ?_, ?_, ?_, ?_⟩, g, hd, ?_⟩
  · intro w i
    rw [pitched, pow_right_comm, ht, one_pow]
  · simp [pitched]
  · intro a b i
    have eqt : t (a * b) = t a * toGalois K a (t b) := by
      dsimp only [t]
      rw [map_mul, AlgEquiv.mul_apply, map_div₀, mul_comm, div_mul_div_cancel₀
        ((map_ne_zero _).mpr hy)]
    rw [eqt, ← slide h hq hp a _ (ht b)]
    exact mul_pow ..
  · filter_upwards [(toGalois K).continuous.continuousAt.eventually
        (eventually_gal_apply_eq _ y)] with w hw i
    change toGalois K w y = toGalois K 1 y at hw
    simp [pitched, t, hw, hy]
  · simp [pitched, t, hf, hy]
  · change pitched (t g) (0 : ZMod n) ≠ 1
    simpa [pitched, t, div_eq_one_iff_eq hy] using hg
