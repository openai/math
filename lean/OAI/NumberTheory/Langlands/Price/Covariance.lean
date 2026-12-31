module

public import OAI.NumberTheory.Langlands.Price.Distance
import OAI.NumberTheory.Langlands.Price.Scale
public import OAI.NumberTheory.Langlands.Price.Tangent
public import Mathlib.Analysis.InnerProductSpace.Basic
import OAI.NumberTheory.Langlands.MassBasic

/-!
# A covariance inequality

Let `W` be a bounded charge, small relative to an auxiliary vector
charge `A`, i.e., differences (scaled by object masses) for W are
bounded by L times those for A. Assume
`‖A‖² + t² ≤ M² m²`, with m the mass and t nonnegative subadditive
on cuts. Then
```
  2 R ‖m tangent(W) - conj Z * W‖ ≤ L (R² dispersion + slack)
```
where dispersion and slack are the gaps from `‖Z‖² ≤ m²`, resp.
from the assumption.

This is a covariance estimate by Cauchy--Schwarz (here in Young form):
on fine band subdivisions, tangent(W) is the sum with each W rotated
back by the piece phase. Dispersion measures the variance of these
phases; slack controls variance of A, hence also W.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open scoped ComplexConjugate Real RealInnerProductSpace

variable {C : TriCat.{0}} {P : Price C} {W : C → ℂ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : C → E} {t : C → ℝ} {M R L : ℝ}

@[expose] def dispersion (P : Price C) (X : C) : ℝ := P.mass X ^ 2 - ‖P.Z X‖ ^ 2

lemma dispersion_nonneg (P : Price C) (X : C) : 0 ≤ P.dispersion X :=
  sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (P.norm_Z_le_mass X) _)

private lemma narrow_cov (h : P.BddCharge W) :
    ∃ K, ∀ {d p X}, 0 < d → P.Ioc (p-d) (p+d) X →
        ‖(P.mass X : ℂ) * P.tangent W X - conj (P.Z X) * W X‖ ≤ d * K * P.mass X ^ 2 := by
  obtain ⟨K,k,b⟩ := h.bound
  refine ⟨4 * π * K, ?_⟩
  intro d p X hd x
  have m := P.mass_nonneg X
  have xx : P.Icc (p-d) (p+d) X := ⟨P.high_ge x.1, x.2⟩
  have u := h.norm_tangent_sub_le k b hd.le xx
  have v := P.bddCharge.norm_tangent_sub_le zero_le_one
    (fun Y => by simpa using P.norm_Z_le_mass Y) hd.le xx
  rw [tangent_Z, one_mul] at v
  calc
    _ = ‖(P.mass X : ℂ) * (P.tangent W X - ray (-p) * W X) +
        conj ((P.mass X : ℂ) - ray (-p) * P.Z X) * ray (-p) * W X‖ := by
      congr 1
      rw [map_sub, sub_mul, map_mul, mul_right_comm (conj (ray _)),
        Complex.conj_mul', Complex.conj_ofReal]
      simp
      ring
    _ ≤ _ := (norm_add_le ..).trans <| by
      rw [norm_mul, norm_mul, norm_mul, norm_ray, mul_one, Complex.norm_conj,
        Complex.norm_real, Real.norm_of_nonneg m]
      exact (add_le_add (mul_le_mul_of_nonneg_left u m) (mul_le_mul v (b X)
        (norm_nonneg _) (by positivity))).trans (le_of_eq (by ring))

/-- Variance budget based at the values a,b,m; linear in the other data. -/
private def budget (M : ℝ) (m : ℝ) (a : E) (b : ℝ) (n : ℝ) (a' : E) (b' : ℝ) : ℝ :=
  (M^2 * m^2 + ‖a‖^2 + b^2) * n - 2 * m * (⟪a', a⟫ + b' * b)

private lemma budget_add {m b b' b₁ b₂ : ℝ} {a a₁ a₂ : E} {n₁ n₂ : ℝ}
    (hm : 0 ≤ m) (hb : 0 ≤ b) (d : b' ≤ b₁ + b₂) :
    budget M m a b n₁ a₁ b₁ + budget M m a b n₂ a₂ b₂ ≤
      budget M m a b (n₁+n₂) (a₁+a₂) b' := by
  unfold budget
  rw [inner_add_left]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right d hb) hm]

private lemma budget_bound {m b n b' : ℝ} {a a' : E}
    (h : ‖a'‖^2 + b'^2 ≤ M^2 * n^2) :
    ‖m • a' - n • a‖^2 ≤ n * budget M m a b n a' b' := by
  rw [norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.norm_eq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg m), sq_nonneg (m*b' - n*b)]

private lemma budget_self (M m : ℝ) (a : E) (b : ℝ) :
    budget M m a b m a b = m * (M^2 * m^2 - (‖a‖^2 + b^2)) := by
  rw [budget, real_inner_self_eq_norm_sq]
  ring

private def centered (m : ℝ) (z w : ℂ) (n : ℝ) (z' w' u : ℂ) : ℂ :=
  m * (m * u - conj z * w') - conj (m * z' - n * z) * w

private lemma centered_add (m n₁ n₂ : ℝ) (z w z₁ w₁ u₁ z₂ w₂ u₂ : ℂ) :
    centered m z w (n₁+n₂) (z₁+z₂) (w₁+w₂) (u₁+u₂) =
      centered m z w n₁ z₁ w₁ u₁ + centered m z w n₂ z₂ w₂ u₂ := by
  simp only [centered, Complex.ofReal_add, map_sub, map_add, map_mul]; ring

private lemma centered_bound {m b n b' : ℝ} {z w z' w' u : ℂ} {a a' : E}
    (hn : 0 < n) (r : 0 ≤ R) (l : 0 ≤ L)
    (c : ‖z'‖ ≤ n) (h : ‖a'‖^2 + b'^2 ≤ M^2 * n^2)
    (dw : ‖m • w' - n • w‖ ≤ L * ‖m • a' - n • a‖)
    {d K : ℝ} (e : ‖(n : ℂ) * u - conj z' * w'‖ ≤ d * K * n^2) :
    2 * R * ‖centered m z w n z' w' u‖ -
      L * (R^2 * budget 1 m z 0 n z' 0 + budget M m a b n a' b') ≤
      d * (2 * R * m^2 * K) * n := by
  have cz : ‖m • z' - n • z‖^2 ≤ n * budget 1 m z 0 n z' 0 :=
    budget_bound (by simpa using pow_le_pow_left₀ (norm_nonneg _) c 2)
  have v : 2 * R * ‖m • z' - n • z‖ * ‖m • a' - n • a‖ ≤
      n * (R^2 * budget 1 m z 0 n z' 0 + budget M m a b n a' b') := by
    linarith only [mul_le_mul_of_nonneg_left cz (sq_nonneg R),
      budget_bound (m := m) (a := a) (b := b) h,
      sq_nonneg (R * ‖m • z' - n • z‖ - ‖m • a' - n • a‖)]
  have eq : n • centered m z w n z' w' u =
      (m^2) • ((n : ℂ) * u - conj z' * w') + conj (m • z' - n • z) * (m • w' - n • w) := by
    simp only [centered, Complex.real_smul, Complex.ofReal_pow, map_sub, map_mul,
      Complex.conj_ofReal]; ring
  have t : n * ‖centered m z w n z' w' u‖ ≤
      m^2 * (d * K * n^2) + ‖m • z' - n • z‖ * (L * ‖m • a' - n • a‖) := by
    nth_rw 1 [← Real.norm_of_nonneg hn.le]
    rw [← norm_smul, eq]
    apply norm_add_le_of_le
    · rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      gcongr
    · rw [norm_mul, Complex.norm_conj]
      gcongr
  apply le_of_mul_le_mul_left _ hn
  linarith only [mul_le_mul_of_nonneg_left v l, mul_le_mul_of_nonneg_left t r]

/-- Covariance controlled by both variances. -/
lemma covariance (hw : P.BddCharge W) (a : IsCharge A) (ht : ∀ X, 0 ≤ t X)
    (sub : ∀ ⦃p X Y Z⦄, P.IsCut p X Y Z → t Y ≤ t X + t Z)
    (h : ∀ X, ‖A X‖^2 + t X^2 ≤ M^2 * P.mass X^2)
    (l : 0 ≤ L) (r : 0 ≤ R) (X : C)
    (dw : ∀ Y, ‖P.mass X • W Y - P.mass Y • W X‖ ≤ L * ‖P.mass X • A Y - P.mass Y • A X‖) :
    2 * R * ‖(P.mass X : ℂ) * P.tangent W X - conj (P.Z X) * W X‖ ≤
      L * (R^2 * P.dispersion X + (M^2 * P.mass X^2 - (‖A X‖^2 + t X^2))) := by
  have zero {Y} (z : P.mass Y = 0) :
      P.Z Y = 0 ∧ W Y = 0 ∧ P.tangent W Y = 0 ∧ A Y = 0 ∧ t Y = 0 := by
    obtain ⟨k,_,b⟩ := hw.bound
    refine ⟨by simpa [z] using P.norm_Z_le_mass Y, by simpa [z] using b Y,
      by simpa [z] using hw.norm_tangent_le b Y, norm_eq_zero.mp ?_, ?_⟩ <;>
      have hy := h Y <;> rw [z] at hy <;> nlinarith only [hy]
  rcases (P.mass_nonneg X).eq_or_lt with z | m
  · obtain ⟨zz,w,u,aa,b⟩ := zero z.symm
    simp [dispersion, ← z, zz, aa, b]

  let c Y := centered (P.mass X) (P.Z X) (W X) (P.mass Y) (P.Z Y) (W Y) (P.tangent W Y)
  let f Y := 2 * R * ‖c Y‖ - L * (
    R^2 * budget 1 (P.mass X) (P.Z X) 0 (P.mass Y) (P.Z Y) 0 +
    budget M (P.mass X) (A X) (t X) (P.mass Y) (A Y) (t Y))
  obtain ⟨K, b⟩ := narrow_cov hw
  have u : f X ≤ 0 := by
    refine P.nonpos_of_narrow f (2 * R * P.mass X^2 * K) ?_ ?_ X
    · intro p Y₁ Y Y₂ cut
      dsimp only [f,c]
      rw [P.mass_split cut, P.isCharge cut.ext, hw.charge cut.ext,
        hw.tangent_split cut, centered_add, a cut.ext,
        sub_add_sub_comm, ← mul_add, ← mul_add, add_add_add_comm (R^2 * _), ← mul_add]
      gcongr
      · exact norm_add_le ..
      · exact budget_add m.le le_rfl (by simp)
      · exact budget_add m.le (ht _) (sub cut)
    · intro d p Y hd _ y
      rcases (P.mass_nonneg Y).eq_or_lt with z | n
      · obtain ⟨zz,w,v,aa,b'⟩ := zero z.symm
        simp [f,c,centered,budget, ← z, zz,w,v,aa,b']
      exact centered_bound n r l (P.norm_Z_le_mass Y) (h Y) (dw Y) (b hd y)
  dsimp only [f,c,centered] at u
  rw [budget_self, budget_self, sub_self, map_zero, zero_mul, sub_zero, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg m.le] at u
  apply le_of_mul_le_mul_left _ m
  unfold dispersion
  linarith only [u]

/-- Unit-charge special case. -/
lemma unit_covariance (h : IsCharge W) (b : ∀ X, ‖W X‖ ≤ P.mass X) (X : C) :
    2 * ‖(P.mass X : ℂ) * P.tangent W X - conj (P.Z X) * W X‖ ≤
      P.dispersion X + (P.mass X^2 - ‖W X‖^2) := by
  have hb : P.BddCharge W := ⟨h, 1, zero_le_one, by simpa⟩
  simpa using covariance (t := fun _ => 0) (M := 1) hb h (fun _ => le_rfl)
    (by simp) (fun Y => by simpa using pow_le_pow_left₀ (norm_nonneg _) (b Y) 2)
    zero_le_one zero_le_one X (by simp)

variable {Q : Price C} {d : ℝ}

lemma Close.bddCharge (c : P.Close Q d) : P.BddCharge Q.Z :=
  ⟨Q.isCharge, _, (Real.exp_pos d).le, fun Y => (Q.norm_Z_le_mass Y).trans (c.mass Y)⟩

lemma quarter_exp : Real.exp (1/4) ≤ 4/3 := by
  have := Real.add_one_le_exp (-(1/4))
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at this
  linarith

lemma Close.quarter_error (c : P.Close Q (1/4)) : P.Error Q.Z (1/3) :=
  fun X => (c.error X).trans
    (mul_le_mul_of_nonneg_right (by linarith [quarter_exp]) (P.mass_nonneg X))

/-- The mass tangent gives a local minorant in modulus. -/
lemma Close.tangent_norm (c : P.Close Q (1/4)) (X : C) :
    ‖P.tangent Q.Z X‖ ≤ Q.mass X := by
  have f := (c.bddCharge.sub P.bddCharge).norm_tangent_le c.quarter_error X
  rw [c.bddCharge.tangent_sub P.bddCharge, P.tangent_Z] at f
  have h : 0 ≤ turnIm (0 - 1/2) (P.tangent Q.Z X) := by
    rw [turnIm_sub_half, turnRe_zero_left]
    have := (abs_le.mp (Complex.abs_re_le_norm (P.tangent Q.Z X - P.mass X))).1
    rw [Complex.sub_re, Complex.ofReal_re] at this
    linarith [P.mass_nonneg X]
  obtain ⟨u,⟨a,b⟩,v⟩ := exists_onRay_of_turnIm_nonneg h
  have eq : (Q.scale 1 (-u)).Z = fun Y => ray (-u) * Q.Z Y := by
    funext Y
    simp [Q.scale_Z zero_lt_one]
  have e := (c.disp.trans (Q.disp_scale 1 (-u))).tangent_le
    (by rw [← le_sub_iff_add_le', abs_le]; constructor <;> linarith)
    (by rw [eq]; exact c.bddCharge.mul _) X
  rw [eq, tangent_mul, Q.scale_mass zero_lt_one, one_mul] at e
  rwa [← v.turnRe_self]

private lemma cov_sq (m : ℝ) (z q : ℂ) :
    ‖m^2 + conj z * (q-z)‖^2 =
      m^2 * ‖q‖^2 + (m^2 - ‖z‖^2) * (m^2 - ‖q-z‖^2) := by
  simp only [Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.add_re,
    Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im, pow_two, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma Close.dispersion_le (c : P.Close Q (1/4)) {X : C}
    (cov : ‖(P.mass X : ℂ) * P.tangent (fun Y => Q.Z Y - P.Z Y) X -
      conj (P.Z X) * (Q.Z X - P.Z X)‖ ≤ P.dispersion X / 16) :
    P.dispersion X ≤ 2 * Q.dispersion X := by
  rw [c.bddCharge.tangent_sub P.bddCharge, tangent_Z] at cov
  let m := P.mass X
  let D := P.dispersion X
  have mp : 0 ≤ m := P.mass_nonneg X
  have dp : 0 ≤ D := P.dispersion_nonneg X
  have dm : D ≤ m^2 := sub_le_self _ (sq_nonneg _)
  have n : ‖(m : ℂ)^2 + conj (P.Z X) * (Q.Z X - P.Z X)‖ ≤ m * Q.mass X + D/16 := by
    rw [show (m : ℂ)^2 + conj (P.Z X) * (Q.Z X - P.Z X) =
        m * P.tangent Q.Z X - (m * (P.tangent Q.Z X - m) -
          conj (P.Z X) * (Q.Z X - P.Z X)) by ring]
    refine (norm_sub_le ..).trans (add_le_add ?_ cov)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg mp]
    exact mul_le_mul_of_nonneg_left (c.tangent_norm X) mp
  have qm : Q.mass X ≤ 4/3 * m :=
    (c.mass X).trans (mul_le_mul_of_nonneg_right quarter_exp mp)
  have qz : ‖Q.Z X - P.Z X‖ ≤ 1/3 * m := c.quarter_error X
  have u := pow_le_pow_left₀ (norm_nonneg _) n 2
  rw [cov_sq] at u
  change _ + D * _ ≤ _ at u
  change D ≤ _
  rcases mp.eq_or_lt with z|pos
  · rw [← z] at dm
    linarith [Q.dispersion_nonneg X]
  apply le_of_mul_le_mul_left _ (pow_pos pos 2)
  unfold dispersion
  linarith only [u, mul_le_mul_of_nonneg_left dm dp,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) qz 2) dp,
    mul_le_mul_of_nonneg_left qm (mul_nonneg dp mp),
    mul_nonneg dp (sq_nonneg m)]

/-- For objects near-pure at Q, an inequality controlled by mass at P
is controlled by charge norm at P instead, up to an error in terms of
dispersion at Q. This uses a variance buffer for an auxiliary vector
charge controlling the variations from P to Q. -/
lemma Close.schwarz {s : ℝ} (c : P.Close Q (1/4))
    (a : IsCharge A) (ht : ∀ X, 0 ≤ t X)
    (sub : ∀ ⦃p X Y Z⦄, P.IsCut p X Y Z → t Y ≤ t X + t Z)
    (hs : 0 ≤ s) (h : ∀ X, ‖A X‖^2 + t X^2 ≤ s * P.mass X^2)
    (l : 0 ≤ L) (small : 16 * L * √s ≤ 1) (X : C)
    (dw : ∀ Y, ‖P.mass X • (Q.Z Y - P.Z Y) - P.mass Y • (Q.Z X - P.Z X)‖ ≤
      L * ‖P.mass X • A Y - P.mass Y • A X‖) :
    ‖A X‖^2 + t X^2 ≤ s * (‖P.Z X‖^2 + 2 * Q.dispersion X) := by
  rcases hs.eq_or_lt with rfl|sp
  · simpa using h X
  rcases le_total (‖A X‖^2 + t X^2) (s * ‖P.Z X‖^2) with cheap|sat
  · exact cheap.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by have := Q.dispersion_nonneg X; positivity)) hs)
  refine (h X).trans (mul_le_mul_of_nonneg_left ?_ hs)
  rw [← sub_le_iff_le_add']
  refine c.dispersion_le ?_
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * √s)
  refine (covariance (M := √s) (c.bddCharge.sub P.bddCharge) a ht sub
    (by rw [Real.sq_sqrt hs]; exact h) l (Real.sqrt_nonneg s) X dw).trans ?_
  rw [Real.sq_sqrt hs]
  calc
    _ ≤ L * (s * P.dispersion X + s * P.dispersion X) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (by unfold dispersion; linarith only [sat])) l
    _ = 16 * L * √s * (2 * √s * (P.dispersion X / 16)) := by
        linarith only [congrArg (fun y => L * y * P.dispersion X) (Real.sq_sqrt hs)]
    _ ≤ _ := mul_le_of_le_one_left
        (by have := P.dispersion_nonneg X; positivity) small

end OAI.NumberTheory.Langlands.Price
