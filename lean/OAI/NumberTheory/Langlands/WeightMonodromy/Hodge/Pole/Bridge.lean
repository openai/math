module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Chords
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Template
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Lift
public import OAI.ArithmeticGeometry.Langlands.FF.Divisors
public import OAI.ArithmeticGeometry.Langlands.Sen.CC.CCAPI

/-!
# Transporting Padé constraints

Given a chord (precision J, order N), conjugate using the frame. A lift of
the defect then produces annulus coefficients satisfying the same jet
vanishing. With the additional factor t^(N-J) this gives pole cancellation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands.FF ArithmeticGeometry.Langlands.Sen.CC

variable [PeriodRings] [Theory] [Theta] [PeriodRingModel] [PeriodRealization]
  {p : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d] {b : Band p}
  (F : Frame b d) (D : Dynamics p d)

local notation "σ" => b.truncate (BdRPlus.ofCircle p)
local notation "t₀" => t p (Cp p) b.I
local notation "Q" => ℚ_[p]

variable [TLaws] in
lemma band_zero [Divisors] (x : b.R) (J : ℕ) :
    σ J x = 0 ↔ t₀ ^ J ∣ x := by
  rw [t_pow_dvd_one (I := b.I) ⟨b.lt.le,b.gt.le⟩ Region.full_Icc]
  · exact cut_eq_zero (b.center x)
  refine only_zero_node p fun s hs => ⟨lt_of_lt_of_le ?_ hs.1, lt_of_le_of_lt hs.2 ?_⟩
  · rw [← one_div, div_lt_iff₀ (zero_lt_one.trans (one_lt_p p))]
    exact b.gt
  · exact mul_lt_of_lt_one_left (zero_lt_one.trans (one_lt_p p)) b.lt

variable [TLaws] in
lemma truncate_t (J : ℕ) : σ J t₀ = Trunc.t p J := by
  simp only [Band.truncate, Band.center, AlgHom.comp_apply, res_t, BdRPlus.ofCircle_t, Trunc.t]

lemma truncate_sheet (J i : ℕ) (x : Plus p) :
    σ J (sheet b.I i x) = cutAt J i x := by
  simp only [Band.truncate, Band.center, sheet, restrict, cutAt, cut, AlgHom.comp_apply, B.res_res]

variable {J : ℕ}

def embed : Jet D.K J →ₐ[Q] Trunc p J := (Jet.val D.K J).restrictScalars Q

def rotate (R : Matrix d d (Jet D.K J)) : Matrix d d (Trunc p J) :=
  (σ J).mapMatrix F.B * (embed D).mapMatrix R * (σ J).mapMatrix F.Binv

lemma rotate_mul (R : Matrix d d (Jet D.K J)) :
    rotate F D R * (σ J).mapMatrix F.B =
      (σ J).mapMatrix F.B * (embed D).mapMatrix R := by
  rw [rotate, mul_assoc, ← map_mul, F.Binv_mul, map_one, mul_one]

lemma recover (R : Matrix d d (Jet D.K J)) :
    (σ J).mapMatrix F.Binv * (rotate F D R * (σ J).mapMatrix F.B) =
      (embed D).mapMatrix R := by
  rw [rotate_mul, ← mul_assoc, ← map_mul, F.Binv_mul, map_one, one_mul]

lemma rotate_res_ne {M : ℕ} (h : M ≤ J) (R : Matrix d d (Jet D.K J))
    (hn : R.map (Jet.res D.K h) ≠ 0) :
    (rotate F D R).map (Trunc.res p h) ≠ 0 := by
  intro hz
  change (Trunc.res p h).mapMatrix (rotate F D R) = 0 at hz
  have h0 : (Trunc.res p h).mapMatrix ((embed D).mapMatrix R) = 0 := by
    rw [← recover F, map_mul, map_mul, hz, zero_mul, mul_zero]
  apply hn
  ext i j
  apply Jet.val_injective
  rw [Matrix.map_apply, Jet.val_res, Matrix.zero_apply, map_zero]
  exact congrFun (congrFun h0 i) j

variable (hc : Compatible (BdRPlus.ofCircle p) F D)

include hc

lemma mix_truncate (q : ℕ → Q) (k : ℕ) :
    (σ J).mapMatrix (mix q F.U k) =
      (σ J).mapMatrix F.B * (embed D).mapMatrix (mix q (D.coeff J) k) := by
  rw [mix, mix, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (σ J).mapMatrix (F.U i) =
      (σ J).mapMatrix F.B * (embed D).mapMatrix (D.coeff J i) := hc J i
  rw [map_smul, map_smul, h, mul_smul_comm]

lemma rotate_jet (q : ℕ → Q) (n k : ℕ)
    (R : Matrix d d (Jet D.K J)) (g : b.R) (s : Matrix d d b.R)
    (hs : (σ J).mapMatrix s = σ J g • rotate F D R) :
    (σ J).mapMatrix (g • mix q F.U k - s * mix (spike n : ℕ → Q) F.U k) =
      σ J g • ((σ J).mapMatrix F.B *
        (embed D).mapMatrix
          (mix q (D.coeff J) k - R * mix (spike n : ℕ → Q) (D.coeff J) k)) := by
  rw [map_sub, map_mul, hs, mapMatrix_smul, mix_truncate F D hc, mix_truncate F D hc,
    smul_mul_assoc, ← mul_assoc, rotate_mul, map_sub, map_mul, mul_sub, smul_sub, mul_assoc]

variable [TLaws] [Divisors]

lemma vanishing (q : ℕ → Q) (n N : ℕ)
    (R : Matrix d d (Jet D.K J)) (hR : Chord D J N n q R)
    (g : b.R) (s : Matrix d d b.R)
    (hs : (σ J).mapMatrix s = σ J g • rotate F D R)
    (k : ℕ) (hk : k ≤ N) :
    Splits (t₀ ^ J)
      (t₀ ^ (N-k) • (g • mix q F.U k - s * mix (spike n : ℕ → Q) F.U k)) := by
  have ht : σ J (t₀ ^ (N-k)) = embed D (Jet.t D.K J ^ (N-k)) := by
    rw [map_pow, truncate_t, map_pow]; exact congrArg (· ^ (N-k)) (Jet.val_t ..).symm
  have hm : (σ J).mapMatrix (t₀ ^ (N-k) •
      (g • mix q F.U k - s * mix (spike n : ℕ → Q) F.U k)) = 0 := by
    rw [mapMatrix_smul, rotate_jet F D hc q n k R _ _ hs, smul_comm, ht, ← mul_smul_comm,
      ← mapMatrix_smul, hR k hk, map_zero, mul_zero, smul_zero]
  exact fun i j => (band_zero _ _).mp (congrFun (congrFun hm i) j)

omit hc [PeriodRings] [PeriodRingModel] [PeriodRealization] [Divisors]
  [Fintype d] [DecidableEq d] in
lemma splits_shift (M : Matrix d d b.R) (k N u : ℕ) (hk : k ≤ N) (hN : u+J = N)
    (h : Splits (t₀ ^ J) (t₀ ^ (N-k) • M)) (a : ℕ) :
    Splits (t₀ ^ k) (sheet b.I a (T p ^ u) • M) := by
  have ht : t₀ ^ u ∣ sheet b.I a (T p ^ u) := by
    rw [map_pow]
    simp only [sheet, AlgHom.comp_apply, twist_T, restrict, map_mul, res_t]
    exact pow_dvd_pow_of_dvd (dvd_mul_left _ _) _
  intro i j
  change _ ∣ _ * M i j
  rw [← mul_dvd_mul_iff_left (pow_ne_zero (N-k) (show t₀ ≠ 0 from t_ne_zero)),
    ← pow_add, Nat.sub_add_cancel hk, mul_left_comm]
  conv_lhs => rw [← hN, pow_add]
  exact mul_dvd_mul ht (h i j)

theorem cancel (q : ℕ → Q) (n N : ℕ)
    (R : Matrix d d (Jet D.K J)) (hR : Chord D J N n q R)
    (g : Plus p) (s : Matrix d d (Plus p)) (a : ℕ)
    (hs : s.map (cutAt J a) = cutAt J a g • rotate F D R)
    (k : ℕ) (hk : k ≤ N) (r L : ℕ) (hN : r+L+J = N) :
    Splits (t₀ ^ k)
      (sheet b.I a (T p ^ r * (T p ^ L * g)) • mix q F.U k -
        (T p ^ r • T p ^ L • s).map (sheet b.I a) * mix (spike n : ℕ → Q) F.U k) := by
  let G := sheet b.I a g
  let S := (sheet b.I a).mapMatrix s
  have hcut : (σ J).mapMatrix S = σ J G • rotate F D R := by
    unfold G
    rw [truncate_sheet, ← hs]
    exact Matrix.ext fun i j => truncate_sheet J a (s i j)
  have hv := vanishing F D hc q n N R hR G S hcut k hk
  rw [← mul_assoc, ← mul_smul, ← pow_add, map_mul, mul_smul]
  rw [show (T p ^ (r+L) • s).map (sheet b.I a) = _ from mapMatrix_smul _ _ _,
    smul_mul_assoc, ← smul_sub]
  exact splits_shift _ k N _ hk hN hv a

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
