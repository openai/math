module

public import OAI.NumberTheory.ShaAV.MX.Sizes
public import OAI.NumberTheory.ShaAV.SF.Jets.FiniteAPI

/-!
# Arithmetic of transfer prices

Here are the inequalities converting height bounds, expressed via
the degree and levels, into the units used for pricing. Global log-cost
of the interpolating matrix is allowed to be `J*T^6`; this coarse bound
uses the slack in the choice of parameters. Constants of the fixed
geometric setup are assumed to have become ≤ Y.
-/

public section
noncomputable section

namespace SAV.MX.DynData

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Jets.Raw

variable {X : AV} (A : DynData X) {l j : ℕ} {C : ℝ}

/-- Price bound per switch term. -/
lemma price_switch (hC : 0 ≤ C) (hY : C ≤ A.u.Y) (i : A.u.Index)
    (hi : A.u.lvl i = 2^l) {h : ℝ} (hh : h ≤ A.u.allowance i) :
    A.J l j * (A.T l : ℝ)^6 + C * A.J l j * (l + 1 + 4^l * h) ≤
      j * charge A.u i := by
  have hl := A.level_bound (hi ▸ A.u.lvl_dvd i : 2^l ∣ A.u.D)
  have hd : (4 : ℝ)^l = (A.u.lvl i : ℝ)^2 := by
    rw [hi, Nat.cast_pow, pow_right_comm]
    norm_num
  rw [hd]
  cases i with
  | none =>
    have hne : 2^l ≠ A.u.D := hi ▸ A.dF_lt.ne
    simp only [ParamV.allowance, ParamV.lvl, charge] at hh ⊢
    money (budget := 600000) only [hC, hY, hh, hl, A.rate_coarse hne, A.T_coarse hne]
  | some i =>
    have he : 2^l = A.u.D := hi.symm
    simp only [ParamV.allowance, ParamV.lvl, charge] at hh ⊢
    money (budget := 600000) only [hC, hY, hh, hl, A.rate_full he, A.T_full he]

lemma price_tor (hC : 0 ≤ C) (hY : C ≤ A.u.Y)
    (hd : 2^l ∣ A.u.D) (hl : 2^l ≠ A.u.D) :
    A.J l j * (A.T l : ℝ)^6 + C * A.J l j * (l + 1 + 4^l * 0) ≤
      j * A.u.L ^ 900 := by
  money (budget := 600000) only [hC, hY, A.level_bound hd, A.rate_coarse hl, A.T_coarse hl]

lemma price_formal (hC : 0 ≤ C) (hY : C ≤ A.u.Y)
    (hl : 2^l = A.u.D) (hj : 0 < j) :
    (A.J l j * (A.T l : ℝ)^6 + C * A.J l j * (l+1)) / j + C * (l+1) ≤
      A.u.L ^ 2 / 4 := by
  money (budget := 600000) only [hC, hY, hj, A.level_bound (dvd_of_eq hl), A.rate_full hl, A.T_full hl]

lemma price_growth (hC : 0 ≤ C) (hj : 0 < j) :
    (A.J l j * (A.T l : ℝ)^6 + C * A.J l j) / j + C ≤
      A.rate l * ((A.T l : ℝ)^6 + C) + C := by
  rw [mul_comm C, ← mul_add, mul_div_right_comm]
  have h : (A.J l j : ℝ) / j ≤ A.rate l :=
    (div_le_iff₀' (by positivity)).mpr (A.J_le l j)
  gcongr

lemma price_RI {s n : ℕ} (hC : 0 ≤ C) (hY : C ≤ A.u.Y)
    (hs : (s : ℝ) ≤ A.u.Y) (hd : 2^l ∣ A.u.D) (hn : n ≤ A.J l j) :
    (s + 1) * (C * ((A.T l : ℝ)^4 + l + 1) * n) ≤
      A.J l j * (A.T l : ℝ)^6 := by
  money only [hC, hY, hs, hn, A.level_bound hd]

lemma packet_degree [NNData] (l j : ℕ) :
    A.T l * A.N l j ≤ (A.T l - 1) * X.e * A.J l j := by
  have hT : A.T l * (A.T l - 2) ≤ (A.T l - 1)^2 := by
    set x := A.T l - 2
    have h : 2 ≤ A.T l := by money
    have e : A.T l - 1 = x + 1 := by omega
    rw [e, show A.T l = x + 2 by omega]
    nlinarith only
  unfold N H J
  calc
    _ ≤ A.T l * (X.e * ((A.T l - 2) * A.t l j)) :=
      Nat.mul_le_mul_left _ (Nat.sub_le ..)
    _ = (A.T l * (A.T l - 2)) * (X.e * A.t l j) := by ring
    _ ≤ ((A.T l - 1)^2) * (X.e * A.t l j) := Nat.mul_le_mul_right _ hT
    _ = _ := by ring

end SAV.MX.DynData
