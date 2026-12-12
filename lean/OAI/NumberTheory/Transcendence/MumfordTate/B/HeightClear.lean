module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.HeightP
public import OAI.NumberTheory.Transcendence.MumfordTate.B.HeightOther

/-!
# Denominators for the whole packet

For fixed k and fixed vertical Cloud cost there is a uniform
denominator (independent of level).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B

open Curves RCost L Deep
open scoped Matrix Kronecker Polynomial PowerSeries

variable {T F U Sh : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  [Fintype U] [DecidableEq U] [Fintype Sh] [DecidableEq Sh]
  {C : Core T F} {p m l : ℕ} [Fact p.Prime] {s t : Shape}

namespace Plan

open Rat.AbsoluteValue VerticalProbe OtherProbe

lemma rat_integer (x : ℚ) (h : ∀ (q : ℕ) [Fact q.Prime], padic q x ≤ 1) :
    ∃ z : ℤ, x = z := by
  refine ⟨x.num, ((Rat.den_eq_one_iff _).mp
    (Nat.eq_one_iff_not_exists_prime_dvd.mpr fun q hq => ?_)).symm⟩
  let : Fact q.Prime := ⟨hq⟩
  rw [← hq.coprime_iff_not_dvd, ← Padic.norm_natCast_eq_one_iff, ← PadicInt.coe_natCast]
  exact PadicInt.isUnit_iff.mp (PadicInt.isUnit_den x (by rw [← PX.padic_apply]; exact h q))

lemma clear_two (p : ℕ) [Fact p.Prime] (R : ℝ) {d : ℕ} (hd : d ≠ 0) (N : ℕ) :
    ∃ d', d' ≠ 0 ∧ ∀ x : ℚ, padic p x ≤ R →
      (∀ (q : ℕ) [Fact q.Prime], q ≠ p → padic q x ≤ ((padic q d)⁻¹)^N) → Cleared d' x := by
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt R hp
  refine ⟨p^j * d^N, mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) (pow_ne_zero _ hd), fun x h hx => rat_integer _ fun q _ => ?_⟩
  rw [Nat.cast_mul, map_mul, map_mul]
  rcases eq_or_ne q p with rfl|hne
  · rw [Nat.cast_pow, map_pow, PX.padic_apply, Rat.cast_natCast, Padic.norm_p,
      inv_pow, mul_assoc, inv_mul_le_iff₀ (by positivity), mul_one]
    exact (mul_le_of_le_one_left ((padic q).nonneg _) (nat_le q (d^N))).trans (h.trans hj.le)
  · rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_right (nat_le q _)
      (mul_nonneg ((padic q).nonneg _) ((padic q).nonneg _))).trans ?_
    rw [one_mul, Nat.cast_pow, map_pow,
      ← le_div_iff₀' (pow_pos ((padic q).pos (by exact_mod_cast hd)) _), one_div, ← inv_pow]
    exact hx q hne

lemma cleared_sum {I : Type} [Fintype I] {d : ℕ} {f : I → ℚ}
    (h : ∀ i, Cleared d (f i)) : Cleared d (∑ i, f i) := by
  choose z hz using h
  exact ⟨∑ i, z i, by simp [Finset.mul_sum, hz]⟩

variable (P : Plan T F U) (k : ℕ)

abbrev pr {tag : Tag C p m} (g : Cloud p (P.depth k) tag.A (F ⊕ U)) (H : ℝ) (i : ℕ) :=
  Primal g H (P.shape k i)

abbrev du {tag : Tag C p m} (g : Cloud p (P.depth k) tag.A (F ⊕ U)) (H : ℝ) (i : ℕ) :=
  Dual g H (P.shape k i)

structure Cleans (d : ℕ) (tag : Tag C p m) (fr : tag.A.Frame Sh)
    (g : Cloud p (P.depth k) tag.A (F ⊕ U)) : Prop where
  pair {i H v u} : P.du k g H i v → P.pr k g H i u → ∀ j,
    Cleared d ((RCost.pair v u).coeff j)
  cusp {i H v u} : i < P.len → P.du k g H (i+1) v → P.pr k g H i u → ∀ r y x j,
    Cleared d (PowerSeries.coeff j (read fr v u (P.raws k tag fr r i) y x))

variable [MatricesTheorem] [Cover.SpectralKit]

lemma cleans [NeZero (P.depth k)] (dec : Decaying p C) (c : ℕ) :
    ∃ d, d ≠ 0 ∧ ∀ {m} (tag : Tag C p m)
      {Sh : Type} [Fintype Sh] [DecidableEq Sh] (fr : tag.A.Frame Sh)
      (g : Cloud p (P.depth k) tag.A (F ⊕ U))
      {G}, tag.Fair G → g.Traces c → tag.Cancels P.W g c → P.Cleans k d tag fr g := by
  obtain ⟨d,den⟩ := exists_den C P.W
  obtain ⟨B,safe⟩ := exists_safe C p P.W c
  let n := 4 * width k P.len * 2
  obtain ⟨d',ne,h⟩ := clear_two p (c * B^n) den.ne n
  have hq (q : ℕ) [Fact q.Prime] : 1 ≤ (padic q d)⁻¹ :=
    (one_le_inv₀ ((padic q).pos (by exact_mod_cast den.ne))).mpr (nat_le q d)
  refine ⟨d',ne,?_⟩
  intro m tag Sh _ _ fr g G fair tr can
  constructor
  · intro i H v u hv hu j
    exact h _ ((VerticalProbe.pair_bound dec.line fr g tr hv hu j).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ safe.one)))
      (fun q _ hn => (OtherProbe.pair_bound hv.toShort hu.toShort hn j).trans
        (one_le_pow₀ (hq q)))
  · intro i H v u hi hv hu r y x j
    have hn : 4*(P.shape k i).d*2 ≤ n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (P.width_mono hi.le))
    rw [P.read_eq _ _ _ _ hi, map_sum]
    exact cleared_sum fun z => h _
      ((VerticalProbe.response_bound P.W _ _ tag fr v u z g dec safe tr can P.fits hv hu j).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ safe.one hn) (by positivity)))
      (fun q _ hne =>
        (OtherProbe.response_bound P.W _ _ tag fr z hne den fair hv.toShort hu.toShort j).trans
          (pow_le_pow_right₀ (hq q) hn))

end Plan

end OAI.NumberTheory.Transcendence.MumfordTate.B
