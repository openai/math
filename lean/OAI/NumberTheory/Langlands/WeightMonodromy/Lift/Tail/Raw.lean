module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Tail
import OAI.NumberTheory.Langlands.Witt.Laurent.DigitSplit

/-!
# Keep the nonnegative digits

Approximate a good period by relative Laurent-Witt elements and
keep just the nonnegative digits. The error estimates, when
comparing to integral Witt vectors, can only improve.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open ArithmeticGeometry.Langlands.FF _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime]

namespace Tail

open Langlands

private lemma sub_digit {x : Laurent p (Abs p)} {w : AinfC p}
    (h : ∀ n : ℕ, w.digit n = x.digit n) (a : AinfC p) (n : ℕ) :
    (w - a).digit n = (x - Laurent.of a).digit n := by
  obtain ⟨l, hl⟩ := x.eventually_digit_zero
  obtain ⟨y, hy⟩ := Laurent.exists_digit (p := p)
    (fun i => if i < 0 then x.digit i else 0) ⟨l, fun i hi => by simp [hl i hi]⟩
  have e : Laurent.of w = x - y := by
    refine Laurent.ext_digit fun i => ?_
    rw [Laurent.digit_split hy]
    by_cases hi : i < 0
    · rw [ite_eq_left hi, Laurent.digit_of_neg _ hi]
    · rw [ite_eq_right hi, ← Int.toNat_of_nonneg (not_lt.mp hi), Laurent.digit_of_nat, h]
  have disj (z : AinfC p) (i : ℤ) : (Laurent.of z).digit i = 0 ∨ y.digit i = 0 := by
    by_cases hi : i < 0
    · exact .inl (Laurent.digit_of_neg _ hi)
    · right; rw [hy, ite_eq_right hi]
  have g : x - Laurent.of a = Laurent.of (w-a) + y := by
    rw [map_sub, e]
    abel
  rw [g, Laurent.digit_add_of_disjoint (disj _), hy, ite_eq_right (by omega), add_zero,
    Laurent.digit_of_nat]

lemma digit_fpow {R : Type*} [CommRing R] [PerfectRing R p] [AG.ZeroCast R p]
    (z : WittVector p R) (N i : ℕ) :
    ((Witt.frob ^ N) z).digit i = z.digit i ^ p ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', RingAut.mul_apply, digit_frob, ih, pow_succ p, pow_mul]

variable [Theory] [WittData] {c : ℕ} {f : Tube p → Tail p}

/-- Approximation in Witt coordinates, tested against integral elements.
The coordinates returned are at scale φ^(-N). -/
lemma raw (hf : (tube p c).core.Good f) {r : ℝ} (hr : 0 < r) (N : ℕ) :
    ∃ w : Tube p → AinfC p, (∀ i, Approx c (fun y => ((w y).coeff i).val.sharp)) ∧
      ∀ y (a : AinfC p) d, r ≤ d → dist (f y) (wmap p a) ≤ d →
        ∀ i, ‖((Witt.frob ^ N) (w y) - a).digit i‖ ≤ (p : ℝ)^i * d := by
  obtain ⟨Z, hZ⟩ := laurent hf hr
  obtain ⟨b, hb⟩ := WittVector.exists_digit (p := p) (fun n => Z.digit n)
  obtain ⟨v, hv⟩ := (Witt.frob ^ N).surjective b
  have rel (n : ℕ) : v.digit n ^ p ^ N = Z.digit n := by rw [← digit_fpow, hv, hb]
  refine ⟨fun y => WittVector.map (ev c y) v, fun i => approx (v.coeff i), ?_⟩
  intro y a d hd h i
  let x := Laurent.map (ev c y) Z
  rw [sub_digit (x := x)]
  · rw [← zpow_natCast]
    refine (curve_le _ _).mp ?_ i
    rw [map_sub, ← dist_eq_norm]
    exact pull_close ((hZ y).trans hd) h
  · intro n
    dsimp only [x]
    rw [digit_fpow, WittVector.map_digit, Laurent.digit_map, ← map_pow, rel]

end Tail
end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
