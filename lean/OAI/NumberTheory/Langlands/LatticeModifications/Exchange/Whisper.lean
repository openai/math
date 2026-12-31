module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Flutter
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.ModelAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Ring
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.TileReg
import OAI.NumberTheory.Langlands.TeichMul
import Mathlib.Tactic.LinearCombination

/-!
# Exchange of gauges with explicit loss

Over perfect rings, jets (with standard tags) allow exchange of gauges after
losing two digits, and uniqueness after losing one digit.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open Langlands

open Langlands.AG JetRing
open _root_.WittVector (teichmuller)

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]
  {l m : ℕ∞} {T : Tile p R}
local notation "W" => WittVector p R
local notation "pW" => (p : W)

omit [ZeroCast R p] in
lemma of_digit_eq (x y : W) :
    of (l := m) x = of y ↔ ∀ i : ℕ, i < m → x.digit i = y.digit i := by
  simp_rw [of_eq_iff, ← WittVector.digit_pow]
  exact forall₂_congr fun i _ => (powMulEquiv R (p^i)).injective.eq_iff

private lemma succ_lt {i : ℕ} (hi : i < l) (h : l+1 ≤ m) :
    ((i+1 : ℕ) : ℕ∞) < m := by
  refine lt_of_lt_of_le ?_ h
  cases l <;> simp_all

lemma tailZero {w : W} (h : l+1 ≤ m) (hw : of (l := m) w = 0) :
    ∃ v, w = pW * v ∧ of (l := l) v = 0 := by
  rw [← map_zero of, of_digit_eq] at hw
  have hd := hw 0 (by simpa using (zero_lt_one.trans_le (le_add_self.trans h)))
  rw [WittVector.zero_digit, WittVector.digit_zero_eq] at hd
  obtain ⟨v,rfl⟩ := p_dvd_of_zero w hd
  refine ⟨v,rfl,?_⟩
  rw [← map_zero of, of_digit_eq]
  intro i hi
  rw [← p_digit_succ, hw _ (succ_lt hi h), WittVector.zero_digit, WittVector.zero_digit]

omit [ZeroCast R p] in
include p in
private lemma nil_digit {x : R} (h : x*x = 0) : x = 0 := by
  obtain ⟨z, ez⟩ := Nat.exists_eq_add_of_le (Fact.out : p.Prime).two_le
  apply (powMulEquiv R p).injective
  rw [map_zero, powMulEquiv_apply, ez, pow_add, sq, h, zero_mul]

private lemma hush_digits {w : W} {q : R} (h : l+1 ≤ m)
    (hw : of (l := m) ((pW - teichmuller p q) * w) = 0) :
    of (l := l) w = 0 := by
  rw [sub_mul, map_sub, sub_eq_zero, eq_comm, of_digit_eq] at hw
  simp only [WittVector.digit_teichmuller_mul] at hw
  have hd (i : ℕ) (hi : i < l) : q * w.digit (i+1) = w.digit i := by
    rw [hw _ (succ_lt hi h), p_digit_succ]
  have step (i : ℕ) (hi : i < l) (hz : q * w.digit i = 0) : w.digit i = 0 := by
    apply nil_digit (p := p)
    nth_rw 1 [← hd i hi]
    rw [mul_right_comm, hz, zero_mul]
  rw [← map_zero of, of_digit_eq]
  simp only [WittVector.zero_digit]
  intro i
  induction i with
  | zero =>
    intro hi
    apply step 0 hi
    rw [hw _ (hi.trans_le (le_self_add.trans h)), p_digit_zero]
  | succ i ih =>
    intro hi
    have lt : i < l := lt_trans (by exact_mod_cast Nat.lt_succ_self i) hi
    apply step _ hi
    rw [hd _ lt, ih lt]

lemma hush_lower (q : R) (h : l+1 ≤ m) :
    Hush (lower (le_self_add.trans h)) (of (pW - teichmuller p q)) := by
  intro x y eq
  obtain ⟨w, hw⟩ := of_surjective (x-y)
  rw [← sub_eq_zero, ← map_sub, ← hw, lower_of]
  apply hush_digits (q := q) h
  rw [map_mul, hw, mul_sub, eq, sub_self]

omit [ZeroCast R p] [PerfectRing R p] in
private lemma in_gap (good : T.Good) : ∃ x y, pW = T.γ * x - y * T.α := by
  obtain ⟨u, hu⟩ := good.unit
  let z := u⁻¹.val
  have hz : (T.ea - T.eg) * z = 1 := hu ▸ u.mul_inv
  refine ⟨T.ea * z, T.eg * z, ?_⟩
  unfold Tile.γ Tile.α
  linear_combination -pW * hz

lemma Tile.Good.stutter_lower (good : T.Good) (h : l+1 ≤ m) :
    Stutter (lower (le_self_add.trans h)) (of T.γ) (of T.α) := by
  intro a b eq
  obtain ⟨a,rfl⟩ := of_surjective a
  obtain ⟨b,rfl⟩ := of_surjective b
  rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub] at eq
  obtain ⟨w,hw,hw0⟩ := tailZero h eq
  obtain ⟨x,y,hxy⟩ := in_gap good
  have e : T.γ * (a - x*w) = T.α * (b - y*w) := by
    linear_combination hw + w * hxy
  obtain ⟨c, hc⟩ := good.pairReg.sep ⟨_,e⟩
  rw [hc, mul_left_comm] at e
  have hc' := good.reg_α.left e
  replace hc := congrArg (of (l := l)) hc
  replace hc' := congrArg (of (l := l)) hc'
  simp only [map_sub, map_mul, hw0, mul_zero, sub_zero] at hc hc'
  simp only [lower_of]
  exact ⟨of c,hc.trans (mul_comm ..),hc'.symm⟩

lemma Tile.Good.flutter_lower (good : T.Good) (h : l+2 ≤ m)
    {r q : R} (hr : of (l := m) T.γ = of (pW - teichmuller p r))
    (hq : of (l := m) T.α = of (pW - teichmuller p q)) :
    Flutter (lower (le_self_add.trans h)) (of T.γ) (of T.α) := by
  have h' : (l+1)+1 ≤ m := by rw [add_assoc]; exact h
  have h'' : l+1 ≤ m := le_self_add.trans h'
  have hc : lower (le_self_add.trans h) =
      (lower (show l ≤ l+1 from le_self_add)).comp (lower (p := p) (R := R) h'') :=
    RingHom.ext fun _ => (lower_lower le_self_add h'' _).symm
  rw [hc]
  apply (good.stutter_lower h').flutter
  · rw [hr, lower_of]
    exact hush_lower _ le_rfl
  · rw [hq, lower_of]
    exact hush_lower _ le_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
