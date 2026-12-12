module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs.IntegralInterpolation
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ExponentialCoordinates
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.PowerSeries.Trunc
import OAI.Analysis.UltrametricPolynomial
import Mathlib.RingTheory.Nilpotent.Exp
import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Exp

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs

open Polynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

/-! ## Truncation and congruence through degree J−1 -/

section

variable {K : Type*} [CommRing K]

def cut (J : ℕ) (f : K[X]) : K[X] := PowerSeries.trunc J f

def jet (J : ℕ) : K[X] →ₐ[K] AdjoinRoot ((X : K[X]) ^ J) := AdjoinRoot.mkₐ _

variable {J : ℕ} {f g : K[X]}

lemma jet_eq : jet J f = jet J g ↔ X ^ J ∣ f - g := AdjoinRoot.mk_eq_mk
lemma jet_zero : jet J f = 0 ↔ X ^ J ∣ f := AdjoinRoot.mk_eq_zero

lemma jet_coeff : jet J f = jet J g ↔ ∀ i < J, f.coeff i = g.coeff i := by
  simp only [jet_eq, X_pow_dvd_iff, coeff_sub, sub_eq_zero]

lemma coeff_cut (J) (f : K[X]) (i) :
    (cut J f).coeff i = if i < J then f.coeff i else 0 := by
  simp [cut, PowerSeries.coeff_trunc]

lemma degree_cut (J) (f : K[X]) : (cut J f).degree < J :=
  PowerSeries.degree_trunc_lt ..

lemma jet_cut (J) (f : K[X]) : jet J (cut J f) = jet J f :=
  jet_coeff.mpr fun i hi => by rw [coeff_cut, ite_eq_left hi]

lemma jet_map {L : Type*} [CommRing L] (h : jet J f = jet J g) (u : K →+* L) :
    jet J (f.map u) = jet J (g.map u) :=
  jet_coeff.mpr fun i hi => by rw [coeff_map, coeff_map, jet_coeff.mp h i hi]
end

/-- Move integer forms across maps, regardless of algebra diamonds. -/
lemma carry {A B F σ : Type*} [CommRing A] [CommRing B]
    [Algebra ℤ A] [Algebra ℤ B] [FunLike F A B] [RingHomClass F A B]
    (φ : F) (x : σ → A) (f : MvPolynomial σ ℤ) :
    φ (MvPolynomial.aeval x f) = MvPolynomial.aeval (fun j => φ (x j)) f :=
  MvPolynomial.comp_aeval_apply x
    { (RingHomClass.toRingHom φ) with commutes' := fun _ => by simp } _

/-! ## Polynomial mass -/

/-- As a payload. -/
def mv {K : Type*} [CommRing K] : K[X] ≃ₐ[K] MvPolynomial Unit K :=
  (MvPolynomial.uniqueAlgEquiv K Unit).symm

section

variable {K : Type*} [CommRing K]

lemma mv_eval {A : Type*} [CommRing A] [Algebra K A] (t : A) (f : K[X]) :
    MvPolynomial.aeval (fun _ => t) (mv f) = aeval t f :=
  MvPolynomial.eval₂_const_uniqueAlgEquiv_symm

lemma mv_coeff (f : K[X]) (d) : AddMonoidAlgebra.coeff (mv f) d = f.coeff (d ()) :=
  MvPolynomial.coeff_uniqueAlgEquiv_symm ..

lemma mv_degree (f : K[X]) : (mv f).totalDegree ≤ f.natDegree := by
  refine Finset.sup_le fun d hd => ?_
  rw [MvPolynomial.mem_support_iff, mv_coeff] at hd
  rw [Finsupp.sum_unique (fun _ => rfl)]
  exact le_natDegree_of_ne_zero hd

lemma mv_monomial (i) (x : K) :
    mv (monomial i x) = MvPolynomial.monomial (Finsupp.single () i) x := by
  simpa [mv] using MvPolynomial.uniqueAlgEquiv_symm_monomial K
    (d := Finsupp.single () i) (r := x)

end

namespace Mass

variable {K : Type*} [NormedCommRing K]

scoped instance : NormedCommRing K[X] := .induced _ _ mv mv.injective

lemma mv_norm (f : K[X]) : ‖mv f‖ = ‖f‖ := rfl

lemma mono (i) (x : K) : ‖monomial i x‖ = ‖x‖ := by
  rw [← mv_norm, mv_monomial, MvPolynomial.norm_monomial]

lemma const (x : K) : ‖C x‖ = ‖x‖ := mono _ _

scoped instance [NormOneClass K] : NormOneClass K[X] where
  norm_one := by rw [← C_1, const, norm_one]

lemma coeff_le (f : K[X]) (i) : ‖f.coeff i‖ ≤ ‖f‖ := by
  simpa only [mv_coeff, Finsupp.single_eq_same, mv_norm] using
    MvPolynomial.norm_coeff_le (Finsupp.single () i) (mv f)

lemma le_of_coeff {L : Type*} [NormedCommRing L] {f : K[X]} {g : L[X]}
    (h : ∀ i, ‖f.coeff i‖ ≤ ‖g.coeff i‖) : ‖f‖ ≤ ‖g‖ := by
  rw [← mv_norm, ← mv_norm]
  refine MvPolynomial.norm_le_of_coeff_le fun d => ?_
  change ‖AddMonoidAlgebra.coeff (mv f) d‖ ≤ ‖AddMonoidAlgebra.coeff (mv g) d‖
  rw [mv_coeff, mv_coeff]
  exact h _

lemma cut_le (J) (f : K[X]) : ‖cut J f‖ ≤ ‖f‖ :=
  le_of_coeff fun i => by rw [coeff_cut]; split; exact le_rfl; simp

lemma map_le {L : Type*} [NormedCommRing L] {φ : K →+* L}
    (h : ∀ x, ‖φ x‖ ≤ ‖x‖) (f : K[X]) : ‖f.map φ‖ ≤ ‖f‖ :=
  le_of_coeff fun i => by rw [coeff_map]; apply h

lemma le_mul {f : K[X]} {n : ℕ} {B : ℝ} (hn : f.natDegree < n)
    (h : ∀ i, ‖f.coeff i‖ ≤ B) : ‖f‖ ≤ n * B := by
  rw [f.as_sum_range' n hn]
  exact (norm_sum_le_of_le (n := fun _ => B) _ fun i _ => by rw [mono]; exact h i).trans (by simp)

/-- Exploit order of vanishing. -/
lemma aeval_high {A : Type*} [NormedCommRing A] [Algebra K A]
    (ha : ∀ x, ‖algebraMap K A x‖ ≤ ‖x‖) {T : A} (ht : ‖T‖ ≤ 1)
    {J : ℕ} {f : K[X]} (h : X ^ J ∣ f) :
    ‖aeval T f‖ ≤ ‖f‖ * ‖T‖ ^ J := by
  rw [← mv_eval]
  refine (MvPolynomial.eval₂Hom_le_l1 (v := normRingSeminorm K) (w := normRingSeminorm A)
    (x := fun _ => T) (r := fun _ => ‖T‖₊) ha (fun _ => le_rfl) _).trans ?_
  refine MvPolynomial.l1_le_of_radiusWeight_le _ (fun d hd => ?_)
  rw [MvPolynomial.radiusWeight_const]
  refine pow_le_pow_of_le_one (norm_nonneg _) ht ?_
  rw [MvPolynomial.mem_support_iff, mv_coeff] at hd
  change J ≤ d.sum (fun _ y => y)
  rw [Finsupp.sum_unique (fun _ => rfl)]
  exact not_lt.mp fun e => hd (X_pow_dvd_iff.mp h _ e)

end Mass

/-! ## Clearing denominators -/

abbrev overZ : Subring ℚ[X] := (mapRingHom (algebraMap ℤ ℚ)).range

def Clears (D : ℕ) (f : ℚ[X]) := (D : ℚ[X]) * f ∈ overZ

namespace Clears

variable {D E : ℕ} {f g : ℚ[X]}

lemma of_mem (D) (h : f ∈ overZ) : Clears D f := mul_mem (natCast_mem _ _) h

lemma mono (h : Clears D f) (he : D ∣ E) : Clears E f := by
  obtain ⟨m, rfl⟩ := he
  rw [Clears, mul_comm D m, Nat.cast_mul, mul_assoc]
  exact mul_mem (natCast_mem _ _) h

lemma mul (h : Clears D f) (k : Clears E g) : Clears (D * E) (f * g) := by
  rw [Clears, Nat.cast_mul, mul_mul_mul_comm]
  exact mul_mem h k

lemma coeff_iff : Clears D f ↔ ∀ i, ∃ a : ℤ, (a : ℚ) = D * f.coeff i := by
  simpa only [coeff_natCast_mul] using!
    (lifts_iff_coeff_lifts (f := algebraMap ℤ ℚ) ((D : ℚ[X]) * f))

lemma cut (h : Clears D f) (J : ℕ) : Clears D (cut J f) := by
  refine coeff_iff.mpr fun i => ?_
  rw [coeff_cut]; split
  · exact coeff_iff.mp h _
  · exact ⟨0, by simp⟩

lemma payload (h : Clears D f) :
    ∃ p : MvPolynomial Unit ℤ, p.map (Int.castRingHom ℚ) = (D : ℚ) • mv f := by
  obtain ⟨p, hp⟩ := h
  refine ⟨mv p, ?_⟩
  rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, nsmul_eq_mul, ← hp]
  ext
  rw [MvPolynomial.coeff_map, mv_coeff, mv_coeff]
  exact (coeff_map ..).symm

lemma compose {σ : Type*} {x : σ → ℚ[X]} (hx : ∀ j, Clears D (x j))
    (f : MvPolynomial σ ℤ) : Clears (D ^ f.totalDegree) (MvPolynomial.aeval x f) := by
  conv => rhs; rw [f.as_sum]
  rw [Clears, map_sum, Finset.mul_sum]
  refine sum_mem fun d hd => ?_
  refine mono ?_ (pow_dvd_pow D (MvPolynomial.le_totalDegree hd))
  rw [Clears, MvPolynomial.aeval_monomial, Nat.cast_pow, mul_left_comm]
  refine mul_mem (by rw [eq_intCast]; exact intCast_mem _ _) ?_
  rw [Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
  exact prod_mem fun j _ => by rw [← mul_pow]; exact pow_mem (hx j) _

end Clears

/-! ## Exponential polynomial -/

/-- `m` terms of exp. -/
def E {A : Type*} [CommRing A] [Module ℚ A] (m : ℕ) (x : A) :=
  ∑ h ∈ Finset.range m, (h.factorial : ℚ)⁻¹ • x ^ h

lemma map_E {A B F : Type*} [CommRing A] [CommRing B]
    [Module ℚ A] [Module ℚ B] [FunLike F A B] [RingHomClass F A B]
    (φ : F) (m : ℕ) (x : A) : φ (E m x) = E m (φ x) := by
  simp only [E, map_sum, map_rat_smul, _root_.map_pow]

lemma E_jet {K : Type*} [CommRing K] [Algebra ℚ K]
    {J m : ℕ} (h : J ≤ m) {f : K[X]} (hf : X ∣ f) :
    jet J (E m f) = jet J (E J f) := by
  rw [map_E, map_E]
  have hj : (jet J f) ^ J = 0 := by
    rw [← _root_.map_pow, jet_zero]
    exact pow_dvd_pow_of_dvd hf _
  exact (IsNilpotent.exp_eq_sum (pow_eq_zero_of_le h hj)).symm.trans (IsNilpotent.exp_eq_sum hj)

lemma clears_E {f : ℚ[X]} (hf : f ∈ overZ) {m h} (hle : m ≤ h + 1) :
    Clears h.factorial (E m f) := by
  rw [Clears, E, Finset.mul_sum]
  refine sum_mem fun i hi => ?_
  refine Clears.mono ?_ (Nat.factorial_dvd_factorial
    (Nat.lt_succ_iff.mp ((Finset.mem_range.mp hi).trans_le hle)))
  rw [Clears, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ,
    smul_inv_smul₀ (by positivity)]
  exact pow_mem hf _

lemma geom_budget {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), x ^ i ≤ (x + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [geom_sum_succ, pow_succ', add_mul, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ih hx) (one_le_pow₀ (by simpa))

open scoped Mass

lemma E_mass (f : ℚ[X]) (m : ℕ) : ‖E (m + 1) f‖ ≤ (‖f‖ + 1) ^ m := by
  refine le_trans ?_ (geom_budget (norm_nonneg f) m)
  refine norm_sum_le_of_le _ (fun i _ => ?_)
  rw [← C_mul']
  refine (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans (norm_pow_le ..))
  rw [Mass.const, norm_inv, ← Rat.norm_cast_real, Rat.cast_natCast, Real.norm_natCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast i.factorial_pos)

/-! ## Geometric division -/

namespace InterpolationContext

variable {p R : ℕ} [Fact p.Prime] (d : InterpolationContext p R)

def Pq : ℚ[X] := d.P.map (algebraMap ℤ ℚ)
def r : ℚ := (d.Pq.coeff 0)⁻¹
def rem : ℚ[X] := 1 - d.Pq * C d.r

def invPoly (J : ℕ) : ℚ[X] :=
  C d.r * ∑ i ∈ Finset.range (J + 1), d.rem ^ i

lemma invPoly_jet (J) : jet J d.Pq * jet J (d.invPoly J) = 1 := by
  have h : X ∣ d.rem := by
    rw [X_dvd_iff, rem, coeff_sub, coeff_one_zero, coeff_mul_C, r, mul_inv_cancel₀, sub_self]
    rw [Pq, coeff_map]
    exact Int.cast_ne_zero.mpr d.P0
  rw [← _root_.map_mul, invPoly, ← mul_assoc,
    show d.Pq * C d.r = 1 - d.rem from (sub_sub_cancel ..).symm, mul_neg_geom_sum,
    map_sub, _root_.map_one,
    jet_zero.mpr ((pow_dvd_pow_of_dvd h _).trans (pow_dvd_pow _ J.le_succ)), sub_zero]

lemma invPoly_clears (J) : Clears (d.r.den ^ (J + 1)) (d.invPoly J) := by
  have hr : Clears d.r.den (C d.r) := by
    rw [Clears, ← C_eq_natCast, ← C_mul, Rat.den_mul_eq_num, map_intCast]
    exact intCast_mem _ _
  have hs : Clears d.r.den d.rem := by
    rw [Clears, rem, mul_sub, mul_one, mul_left_comm]
    exact sub_mem (natCast_mem _ _) (mul_mem (show d.Pq ∈ overZ from ⟨_, rfl⟩) hr)
  rw [pow_succ']
  refine hr.mul ?_
  rw [Clears, Finset.mul_sum]
  refine sum_mem fun i hi => Clears.mono ?_ (pow_dvd_pow _ (Finset.mem_range_succ_iff.mp hi))
  rw [Clears, Nat.cast_pow, ← mul_pow]
  exact pow_mem hs _

lemma invPoly_mass (J) : ‖d.invPoly J‖ ≤ ‖d.r‖ * (‖d.rem‖ + 1) ^ J :=
  (norm_mul_le ..).trans (by
    rw [Mass.const]
    gcongr
    exact (norm_sum_le_of_le _ fun _ _ => norm_pow_le ..).trans (geom_budget (norm_nonneg _) _))

end InterpolationContext

/-! ## Rational polynomials of the path -/

variable {p R n J : ℕ} [Fact p.Prime] {z : Fin n → ℂ_[p]}

/-- An arc project of order J. -/
structure Strip (d : InterpolationContext p R) (J : ℕ) (z : Fin n → ℂ_[p]) where
  pos : 0 < J
  s (i) : d.OffDiagonal J (z i)

namespace Strip

variable {d : InterpolationContext p R} (S : Strip d J z)

def Z (i : Fin n) : ℚ[X] := (S.s i).Z.map (algebraMap ℤ ℚ)

/-- Without trimming to order J. -/
def raw (m : ℕ) : Coord n → ℚ[X] :=
  Sum.elim (fun i => E (m + 1) (S.Z i)) (fun i => 1 + S.Z i)

/-- Coordinates (payload). -/
def Xi (j : Coord n) : ℚ[X] := cut J (S.raw J j)

/-- Approximate quotient (payload). -/
def Q (f : MvPolynomial (Coord n) ℤ) : ℚ[X] :=
  cut J (d.invPoly J * MvPolynomial.aeval S.Xi f)

lemma Z_zero (i) : X ∣ S.Z i := by
  rw [X_dvd_iff, Z, coeff_map, X_dvd_iff.mp (S.s i).zero, _root_.map_zero]

lemma Xi_degree (j) : (S.Xi j).degree < J := degree_cut ..

lemma Xi_raw (j) : jet J (S.Xi j) = jet J (S.raw J j) := jet_cut ..

lemma Xi_coeff (j) {h} (h_order : h < J) : (S.Xi j).coeff h = (S.raw h j).coeff h := by
  refine (jet_coeff.mp (S.Xi_raw j) _ h_order).trans ?_
  cases j with
  | inl i => exact jet_coeff.mp (E_jet (Nat.succ_le_succ h_order.le) (S.Z_zero i)) _ (by omega)
  | inr => rfl

lemma Xi_zero (j) : (S.Xi j).coeff 0 = 1 := by
  rw [S.Xi_coeff _ S.pos]
  cases j with
  | inl i => simp [raw, E]
  | inr i => simp [raw, X_dvd_iff.mp (S.Z_zero i)]

lemma Q_degree (f) : (S.Q f).degree < J := degree_cut ..

lemma Q_jet (f) : jet J (d.Pq * S.Q f) = jet J (MvPolynomial.aeval S.Xi f) := by
  rw [Q, _root_.map_mul, jet_cut, _root_.map_mul, ← mul_assoc, d.invPoly_jet, one_mul]

lemma Q_lift {K : Type*} [CommRing K] [Algebra ℚ K] {x : Coord n → K[X]}
    (hx : ∀ j, jet J ((S.Xi j).map (algebraMap ℚ K)) = jet J (x j))
    (f) :
    jet J (d.P.map (algebraMap ℤ K) * (S.Q f).map (algebraMap ℚ K)) =
      jet J (MvPolynomial.aeval x f) := by
  have h := jet_map (S.Q_jet f) (algebraMap ℚ K)
  rw [Polynomial.map_mul, InterpolationContext.Pq, map_map, ← IsScalarTower.algebraMap_eq] at h
  refine h.trans ?_
  change jet J (mapRingHom (algebraMap ℚ K) (MvPolynomial.aeval S.Xi f)) = _
  rw [carry, carry, carry]
  exact congrArg (fun y => MvPolynomial.aeval y f) (funext hx)

/-! ### Denominators -/

lemma raw_clears (m : ℕ) : ∀ j, Clears m.factorial (S.raw m j) :=
  Sum.rec (fun _ => clears_E ⟨_, rfl⟩ le_rfl) (fun _ => Clears.of_mem _
    (add_mem (one_mem _) ⟨_, rfl⟩))

lemma Xi_clears (j) : Clears J.factorial (S.Xi j) := (S.raw_clears ..).cut _

lemma Xi_clears_coeff (j) {h} (h_order : h < J) :
    ∃ a : ℤ, (a : ℚ) = h.factorial * (S.Xi j).coeff h := by
  rw [S.Xi_coeff _ h_order]
  exact Clears.coeff_iff.mp (S.raw_clears h j) h

lemma Q_clears (f : MvPolynomial (Coord n) ℤ) :
    Clears (d.r.den ^ (J + 1) * J.factorial ^ f.totalDegree) (S.Q f) :=
  ((d.invPoly_clears J).mul (Clears.compose S.Xi_clears f)).cut J

end Strip

/-! ### Mass -/

def InterpolationContext.bw (d : InterpolationContext p R) (J : ℕ) := (J + 2 : ℝ) * d.cap + 1

lemma InterpolationContext.bw_ge (d : InterpolationContext p R) (J) : 1 ≤ d.bw J :=
  le_add_of_nonneg_left (mul_nonneg (by positivity) d.cap_pos.le)

namespace Strip

variable {d : InterpolationContext p R} (S : Strip d J z)

lemma Z_mass (i) : ‖S.Z i‖ + 1 ≤ d.bw J := by
  refine add_le_add_left ((Mass.map_le (by simp) _).trans ?_) _
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    Mass.le_mul (n := J + 2) (Nat.lt_succ_of_le (S.s i).deg) (S.s i).coeff

lemma raw_mass {m} (hm : 0 < m) (j) : ‖S.raw m j‖ ≤ d.bw J ^ m := by
  cases j with
  | inl i => exact (E_mass ..).trans (pow_le_pow_left₀ (by positivity) (S.Z_mass i) _)
  | inr i =>
    refine (norm_add_le ..).trans (le_trans ?_ (le_self_pow₀ (d.bw_ge J) hm.ne'))
    rw [norm_one, add_comm]; exact S.Z_mass _

lemma Xi_mass (j) : ‖S.Xi j‖ ≤ d.bw J ^ J :=
  (Mass.cut_le ..).trans (S.raw_mass S.pos _)

lemma Xi_coeff_le (j) {h} (h_order : h < J) : ‖(S.Xi j).coeff h‖ ≤ d.bw J ^ h := by
  rcases Nat.eq_zero_or_pos h with rfl|hh'
  · rw [S.Xi_zero, norm_one, pow_zero]
  rw [S.Xi_coeff _ h_order]
  exact (Mass.coeff_le ..).trans (S.raw_mass hh' j)

end Strip

/-! ## Completing the interpolation -/

namespace Strip

variable {d : InterpolationContext p R} (S : Strip d J z) (tc : ℂ) (b : Coord n → ℂ)

def pad (j) := (b j - aeval tc (S.Xi j)) / tc ^ J

/-- The interpolated polynomial path. -/
def path (j) := (S.Xi j).map (algebraMap ℚ ℂ) + monomial J (S.pad tc b j)

lemma eval (ht : tc ≠ 0) (j) : (S.path tc b j).eval tc = b j := by
  rw [path, eval_add, eval_map, eval_monomial, pad,
    div_mul_cancel₀ _ (pow_ne_zero _ ht), ← aeval_def, add_sub_cancel]

lemma path_coeff (j h) : (S.path tc b j).coeff h =
    if h < J then ((S.Xi j).coeff h : ℂ) else if J = h then S.pad tc b j else 0 := by
  rw [path, coeff_add, coeff_map, coeff_monomial]
  split_ifs with he hlt hlt
  · omega
  · subst h; rw [coeff_eq_zero_of_degree_lt (S.Xi_degree _), _root_.map_zero, zero_add]
  · rw [add_zero]; rfl
  · rw [coeff_eq_zero_of_degree_lt ((S.Xi_degree _).trans_le (by exact_mod_cast not_lt.mp hlt)),
      _root_.map_zero, zero_add]

lemma path_zero (j) : (S.path tc b j).coeff 0 = 1 := by
  rw [path_coeff, ite_eq_left S.pos, S.Xi_zero, Rat.cast_one]

lemma path_map {K : Type*} [CommRing K] [Algebra ℚ K] (σ : ℂ →ₐ[ℚ] K) (j) :
    (S.path tc b j).map σ.toRingHom =
      (S.Xi j).map (algebraMap ℚ K) + monomial J (σ (S.pad tc b j)) := by
  rw [path, Polynomial.map_add, map_map, Subsingleton.elim
    (σ.toRingHom.comp (algebraMap ℚ ℂ)) (algebraMap ℚ K), map_monomial]
  rfl

lemma pad_map {K : Type*} [Field K] [Algebra ℚ K] (σ : ℂ →ₐ[ℚ] K) (j) :
    σ (S.pad tc b j) = (σ (b j) - aeval (σ tc) (S.Xi j)) / σ tc ^ J := by
  rw [pad, map_div₀, map_sub, _root_.map_pow, aeval_algHom_apply]

end Strip
end OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs
end

/-!
# The local certificate

The arc and division polynomials admit denominators prime to `p`.
The proof uses estimates for the p-adic exponential and polynomial
evaluation on the unit polydisc.
-/

public section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs

noncomputable section

open Polynomial Filter IsUltrametricDist PadGauss
open scoped Topology

variable {p R n J : ℕ} [Fact p.Prime]
local notation "K" => ℚ_[p]
local notation "toK" => algebraMap ℚ K

/-! ## Dropping a denominator factor -/

lemma Clears.away_pow {D h : ℕ} {f : ℚ[X]} (hf : Clears (p ^ h * D) f)
    (hn : ‖f.map toK‖ ≤ 1) : Clears D f := by
  refine Clears.coeff_iff.mpr fun i => ?_
  obtain ⟨a, ha⟩ := Clears.coeff_iff.mp hf i
  rw [Nat.cast_mul, Nat.cast_pow, mul_assoc] at ha
  have hai : (a : K) = (p : K) ^ h * (D * toK (f.coeff i)) := by
    simpa using congrArg (algebraMap ℚ K) ha
  obtain ⟨b, hb⟩ : (p : ℤ) ^ h ∣ a := by
    have hi := (norm_coeff _ i).trans hn
    rw [coeff_map] at hi
    rw [← Padic.norm_int_le_pow_iff_dvd, hai, norm_mul, norm_pow, Padic.norm_p,
      zpow_neg, zpow_natCast, ← inv_pow, norm_mul]
    exact mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one ..)).trans hi)
  rw [hb, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at ha
  have hp := (Fact.out : p.Prime).pos
  exact ⟨b, mul_left_cancel₀ (by positivity) ha⟩

lemma Clears.away {D : ℕ} {f : ℚ[X]} (hf : Clears D f)
    (hn : ‖f.map toK‖ ≤ 1) : Clears (ordCompl[p] D) f :=
  Clears.away_pow (h := D.factorization p) (by rwa [Nat.ordProj_mul_ordCompl_eq_self]) hn

/-! ## Unit bounds -/

lemma uadd {A : Type*} [NormedAddCommGroup A] [IsUltrametricDist A]
    {a b : A} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (norm_add_le_max ..).trans (max_le ha hb)

lemma unit_close {σ A : Type*} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A]
    [Algebra ℤ A] {x y : σ → A} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hx : ∀ j, ‖x j‖ ≤ 1) (hd : ∀ j, ‖x j - y j‖ ≤ r)
    (f : MvPolynomial σ ℤ) :
    ‖MvPolynomial.aeval x f‖ ≤ 1 ∧ ‖MvPolynomial.aeval x f - MvPolynomial.aeval y f‖ ≤ r := by
  have hy (j) : ‖y j‖ ≤ 1 := by
    simpa using InterpolationContext.usub (hx j) ((hd j).trans hr')
  exact OAI.Analysis.norm_aeval_le_one_and_norm_sub_aeval_le f hx hy hr hd

lemma disk_sq : ‖(p : K)‖ ^ 2 < PadicComplex.expRadius p := by
  have hp := (Fact.out : p.Prime).pos
  refine lt_of_lt_of_le ?_ (PadicComplex.inv_p_le_expRadius p)
  rw [← Padic.norm_p, sq]
  exact mul_lt_of_lt_one_right (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne')) Padic.norm_p_lt_one

lemma gauss_E {L : K[X]} (h : ‖L‖ ≤ PadicComplex.expRadius p) (m) : ‖E m L‖ ≤ 1 := by
  refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [← algebraMap_smul K, norm_smul, norm_pow, map_inv₀, map_natCast,
    norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr
      (Nat.cast_ne_zero.mpr i.factorial_ne_zero)), mul_one]
  exact (pow_le_pow_left₀ (norm_nonneg _) h i).trans ((pow_le_pow_of_le_one
    (PadicComplex.expRadius_pos p).le (PadicComplex.expRadius_lt_one p).le (Nat.sub_le i 1)).trans
      (PadicComplex.LogTheory.le_norm_factorial p K i))

lemma tends_E {x : ℂ_[p]} (hx : ‖x‖ < PadicComplex.expRadius p) :
    Tendsto (fun m => E m x) atTop (𝓝 (NormedSpace.exp x)) := by
  simpa [E, Rat.smul_def, div_eq_inv_mul] using (PadicComplex.hasSum_exp hx).tendsto_sum_nat

lemma gauss_trim {f g : K[X]} (hg : g.degree < J) (he : jet J f = jet J g)
    (hf : ‖f‖ ≤ 1) : ‖g‖ ≤ 1 := by
  refine norm_le.mpr fun i => ?_
  rcases lt_or_ge i J with hi|hi
  · rw [← jet_coeff.mp he i hi]
    exact (norm_coeff _ i).trans hf
  · rw [coeff_eq_zero_of_degree_lt (hg.trans_le (by exact_mod_cast hi)), norm_zero]
    exact zero_le_one

lemma cheap_aeval {t : ℂ_[p]} (ht : ‖t‖ ≤ 1)
    {f : K[X]} (h : X ^ J ∣ f) (hf : ‖f‖ ≤ 1) :
    ‖aeval t f‖ ≤ ‖t‖ ^ J := by
  obtain ⟨g, rfl⟩ := h
  rw [norm_mul, norm_pow, norm_X, one_pow, one_mul] at hf
  rw [_root_.map_mul, _root_.map_pow, aeval_X, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) ((norm_aeval ht _).trans hf)

/-! ## The local path -/

namespace Strip

variable {d : InterpolationContext p R} {z : Fin n → ℂ_[p]} (S : Strip d J z)

/-- A local completion, using m terms of the exponential. -/
def plus (m : ℕ) : Coord n → K[X] :=
  Sum.elim (fun i => E m (S.s i).L) (fun i => 1 + (S.s i).L)

lemma plus_tends (j) :
    Tendsto (fun m => aeval d.t (S.plus m j)) atTop (𝓝 (exponentialCoordinates z j)) := by
  cases j <;> simp only [plus, Sum.elim_inl, Sum.elim_inr, map_E, _root_.map_add,
    _root_.map_one, InterpolationContext.OffDiagonal.signal]
  · exact tends_E ((S.s _).small.trans_lt disk_sq)
  · exact tendsto_const_nhds

lemma plus_unit (m) : ∀ j, ‖S.plus m j‖ ≤ 1 := by
  have h (i) := (S.s i).norm.trans disk_sq.le
  exact Sum.rec (fun i => gauss_E (h i) m) fun i =>
    uadd norm_one.le ((h i).trans (PadicComplex.expRadius_lt_one p).le)

lemma plus_straight (m j) : d.q (S.plus m j) = d.q' (S.plus m j) := by
  cases j <;> simp [plus, map_E, InterpolationContext.OffDiagonal.straight]

lemma plus_jet {m} (hm : J ≤ m) (j) :
    jet J (S.plus m j) = jet J ((S.Xi j).map toK) := by
  have hl (i) : jet J (S.s i).L = jet J ((S.Z i).map toK) := by
    rw [Z, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    exact jet_eq.mpr (S.s i).agree
  rw [jet_map (S.Xi_raw _) toK]
  cases j with
  | inl i =>
    change jet J (E m _) = jet J (mapRingHom toK (E _ _))
    rw [map_E (mapRingHom toK), E_jet hm (S.s i).zero_L,
      ← E_jet J.le_succ (S.s i).zero_L, map_E, map_E, hl]
    rfl
  | inr i =>
    simp [raw, plus, hl]

lemma Xi_unit (j) : ‖(S.Xi j).map toK‖ ≤ 1 :=
  gauss_trim (degree_map_le.trans_lt (S.Xi_degree _)) (S.plus_jet le_rfl _) (S.plus_unit ..)

/-- The padded path has integral coefficients at the chosen p-adic embedding. -/
lemma paid {σ : ℂ →ₐ[ℚ] ℂ_[p]} {tc : ℂ} (ht : σ tc = d.t) {b : Coord n → ℂ} {j}
    (hb : dist (σ (b j)) (exponentialCoordinates z j) ≤ ‖d.t‖ ^ J) (i) :
    ‖σ ((S.path tc b j).coeff i)‖ ≤ 1 := by
  rw [path_coeff]
  split
  · have h := (norm_coeff _ i).trans (S.Xi_unit j)
    rw [coeff_map, ← norm_algebraMap' ℂ_[p], ← IsScalarTower.algebraMap_apply] at h
    rwa [map_ratCast]
  split
  · rw [S.pad_map, ht, norm_div, norm_pow, div_le_one (pow_pos (norm_pos_iff.mpr d.t_ne) _),
      ← dist_eq_norm_sub]
    refine (IsUltrametricDist.dist_triangle_max ..).trans (max_le hb ?_)
    refine le_of_tendsto ((S.plus_tends j).dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop J] with m hm
    rw [← aeval_map_algebraMap K d.t (S.Xi j), dist_eq_norm_sub, ← map_sub]
    exact cheap_aeval d.t_lt.le (jet_eq.mp (S.plus_jet hm _))
      (InterpolationContext.usub (S.plus_unit ..) (S.Xi_unit j))
  · simp

/-! ## Quotient integrality -/

variable {f : MvPolynomial (Coord n) ℤ}

lemma Q_unit_aux {m} (hm : J ≤ m)
    (hv : ‖aeval d.t (MvPolynomial.aeval (S.plus m) f)‖ ≤ ‖d.Pk.coeff 0‖ ^ J * d.δ) :
    ‖(S.Q f).map toK‖ ≤ 1 := by
  let W : K[X] := MvPolynomial.aeval (S.plus m) f
  have hw : ‖W‖ ≤ 1 := (unit_close (y := S.plus m)
    le_rfl zero_le_one (S.plus_unit m) (by simp) f).1
  have he : d.q W = d.q' W := by
    unfold W
    rw [carry, carry]
    exact congrArg (fun x => MvPolynomial.aeval x f) (funext (S.plus_straight m))
  have hv' : ‖aeval d.gen W‖ ≤ ‖d.Pk.coeff 0‖ ^ J * d.δ := by
    change ‖d.F.val _‖ ≤ _
    rw [d.val_aeval]
    exact hv
  obtain ⟨V, hV, h⟩ := d.divide hw he hv'
  refine gauss_trim (degree_map_le.trans_lt (S.Q_degree _)) ?_ hV
  have hc : IsCoprime (X ^ J) d.Pk :=
    (irreducible_X.coprime_iff_not_dvd.mpr (mt X_dvd_iff.mp d.Pk0)).pow_left
  refine jet_eq.mpr (hc.dvd_of_dvd_mul_left ?_)
  rw [mul_sub, ← jet_eq, ← jet_eq.mpr h]
  exact (S.Q_lift (fun j => (S.plus_jet hm j).symm) _).symm

lemma Q_unit {σ : ℂ →ₐ[ℚ] ℂ_[p]} {b : Coord n → ℂ}
    (hf : MvPolynomial.aeval b f = 0)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hrJ : r ≤ ‖d.Pk.coeff 0‖ ^ J * d.δ)
    (hb : ∀ j, dist (σ (b j)) (exponentialCoordinates z j) ≤ r) :
    ‖(S.Q f).map toK‖ ≤ 1 := by
  have : ∀ᶠ m in atTop, ∀ j, ‖aeval d.t (S.plus m j) - σ (b j)‖ ≤ r := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [(Metric.tendsto_nhds.mp (S.plus_tends j)) r hr] with m hm
    rw [← dist_eq_norm_sub]
    exact (IsUltrametricDist.dist_triangle_max ..).trans
      (max_le hm.le (by rw [dist_comm]; exact hb j))
  obtain ⟨m, h, hm⟩ := (this.and (eventually_ge_atTop J)).exists
  have hv := (unit_close hr.le hr'
    (fun j => (norm_aeval d.t_lt.le _).trans (S.plus_unit m j)) h f).2
  rw [← carry, ← carry, hf, _root_.map_zero, sub_zero] at hv
  exact S.Q_unit_aux hm (hv.trans hrJ)

end Strip
end
end OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs
