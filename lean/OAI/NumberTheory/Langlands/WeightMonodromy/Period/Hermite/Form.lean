module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Hermite.Jets
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Homogeneous form matrix

Version of period-transfer's integral Hermite lemma.
The row normalizations are slightly different for a simpler
leading coefficient. The last rule for the determinant here
incorporates homogenization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Hermite

open Polynomial Finset
open scoped Matrix

variable {R : Type*} [CommRing R] {l d : ℕ}

/-- Column of powers. -/
def column (d : ℕ) (u : R) : Fin d → R := fun i => u ^ i.val

/-- Explicit cost in determinant. -/
def cost (d : ℕ) (Z : R) : R := (d.factorial * Z ^ (2 * d)) ^ d

private lemma jet_moment (d) (Z x : R) (j) (a : Fin d) :
    jcol d Z x j a = x ^ j * Z ^ a.val * j.choose a := by
  rw [jcol, map_pow, jet_X, mul_pow, ← map_pow, coeff_C_mul, add_comm,
    add_pow, finsetSum_coeff, mul_assoc]
  simp only [one_pow, mul_one, mul_pow, ← map_pow, coeff_mul_natCast, coeff_C_mul, coeff_X_pow]
  rw [sum_eq_single a.val]
  · simp
  · intro b _ h
    simp [Ne.symm h]
  · intro h
    rw [Nat.choose_eq_zero_of_lt (by simp at h; omega)]
    simp

private lemma jet_change [IsDomain R] (d : ℕ) (Z : R) :
    ∃ L D : Mat d R, (Z ^ d • (L * D)).det = cost d Z ∧
      ∀ (x : R) (j : ℕ), x ^ j • (D *ᵥ column d (j : R)) =
        (d.factorial : R) • jcol d Z x j := by
  choose f hf using fun a : Fin d => Nat.factorial_dvd_factorial a.isLt.le
  let D : Mat d R := Matrix.of fun a b =>
    (f a : R) * Z ^ a.val * (descPochhammer R a.val).coeff b
  let L : Mat d R := Matrix.diagonal fun a =>
    a.val.factorial * Z ^ (d - a.val)
  refine ⟨L, D, ?_, fun x j => ?_⟩
  · rw [det_diag _ Fin.val]
    · refine (prod_congr rfl fun a _ => ?_).trans
        (show ∏ _a : Fin d, (d.factorial * Z ^ (2 * d)) = cost d Z by simp [cost])
      have h := (monic_descPochhammer R a.val).coeff_natDegree
      rw [descPochhammer_natDegree] at h
      unfold D
      rw [Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul, Matrix.of_apply,
        h, hf a, Nat.cast_mul, two_mul, pow_add]
      conv_rhs => rhs; rhs; rw [show Z ^ d = Z ^ (d - a.val) * Z ^ a.val by
        rw [← pow_add, Nat.sub_add_cancel a.isLt.le]]
      ring
    · intro a b ne le
      have h : (descPochhammer R a.val).natDegree < b := by
        rw [descPochhammer_natDegree]
        exact lt_of_le_of_ne le (Fin.val_ne_of_ne ne)
      unfold D
      rw [Matrix.smul_apply, Matrix.diagonal_mul, Matrix.of_apply,
        coeff_eq_zero_of_natDegree_lt h, mul_zero, mul_zero, smul_zero]
  · funext a
    have hd : (descPochhammer R a.val).natDegree < d := by
      rw [descPochhammer_natDegree]; exact a.isLt
    have eq := eval_eq_sum_range' hd (j : R)
    rw [← Fin.sum_univ_eq_sum_range, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at eq
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, D, Matrix.of_apply,
      dotProduct, column, jet_moment]
    simp_rw [mul_assoc (_ * Z ^ a.val)]
    rw [← mul_sum, ← eq, hf a, Nat.cast_mul]
    ring

structure Form (d l : ℕ) (q Z : R) where
  lead : Mat d R
  body : Fin l → Mat d R
  det_lead : lead.det = cost d Z
  inj : Function.Injective (q ^ · : ℕ → R)
  relation (j : ℕ) : j < d * l →
    (q ^ j) ^ l • (lead *ᵥ column d (j : R)) =
      ∑ i : Fin l, (q ^ j) ^ i.val • (body i *ᵥ column d (j : R))

variable {q Z : R}

lemma Geo.exists_form [IsDomain R] (h : Geo q Z l) (d : ℕ) :
    Nonempty (Form d l q Z) := by
  obtain ⟨A, hA⟩ := jet_recurrence h d
  obtain ⟨L, D, hd, hD⟩ := jet_change d Z
  refine ⟨Z ^ d • (L * D), fun i => L * A i * D, hd, h.inj, fun j hj => ?_⟩
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, smul_comm, pow_right_comm,
    ← Matrix.mulVec_smul, hD, ← Matrix.mulVec_smul, smul_comm, hA j hj,
    smul_sum, Matrix.mulVec_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Matrix.mulVec_smul, ← hD, Matrix.mulVec_smul, Matrix.mulVec_smul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pow_right_comm]

namespace Form
variable (F : Form d l q Z)

def H (x y : R) : Mat d R :=
  y ^ l • F.lead - ∑ i : Fin l, (x ^ (l - i.val) * y ^ i.val) • F.body i

lemma homogeneous (x y z : R) : F.H (z * x) (z * y) = z ^ l • F.H x y := by
  rw [H, H, mul_pow, smul_sub, smul_smul, smul_sum]
  refine congrArg (_ - ·) (sum_congr rfl fun i _ => ?_)
  rw [mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel i.isLt.le,
    smul_smul]

lemma kernel (x) (j : ℕ) (hj : j < d * l) :
    F.H x (x * q ^ j) *ᵥ column d (j : R) = 0 := by
  have h := F.homogeneous 1 (q ^ j) x
  rw [mul_one] at h
  simp only [h, Matrix.smul_mulVec]
  unfold H
  simp only [one_pow, one_mul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec,
    F.relation j hj, sub_self, smul_zero]

def polynomial (x : R) : Mat d R[X] :=
  Matrix.of fun a b =>
    C (F.lead a b) * X ^ l -
      ∑ i : Fin l, C (x ^ (l - i.val) * F.body i a b) * X ^ i.val

lemma evaluates (x y) : (F.polynomial x).map (evalRingHom y) = F.H x y := by
  ext a b
  simp only [polynomial, H, Matrix.map_apply, Matrix.of_apply, Matrix.sub_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, coe_evalRingHom, eval_sub,
    eval_finsetSum, eval_mul, eval_C, eval_X_pow]
  rw [mul_comm]
  exact congrArg (_ - ·) (sum_congr rfl fun _ _ => mul_right_comm ..)

end Form

lemma rootsPoly.divides {s : Finset ℕ} {f : ℕ → R} {P : R[X]}
    (hr : ∀ i j, i ≠ j → IsLeftRegular (f i - f j))
    (hv : ∀ i ∈ s, P.eval (f i) = 0) :
    rootsPoly s f ∣ P := by
  induction s using Finset.induction_on generalizing P with
  | empty => simp [rootsPoly]
  | @insert i s hi ih =>
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.mpr (hv i (mem_insert_self ..))
    rw [rootsPoly, prod_insert hi]
    refine mul_dvd_mul_left _ (ih fun j hj => ?_)
    apply hr j i (ne_of_mem_of_not_mem hj hi)
    simpa using hv j (mem_insert_of_mem hj)

private lemma poly_eq [Nontrivial R] {P Q : R[X]}
    (hm : Q.Monic) (hd : P.natDegree ≤ Q.natDegree) (hv : Q ∣ P) :
    P = C (P.coeff Q.natDegree) * Q := by
  obtain ⟨W, rfl⟩ := hv
  by_cases hw : W = 0
  · simp [hw]
  rw [hm.natDegree_mul' hw] at hd
  rw [mul_comm, eq_C_of_natDegree_eq_zero (by omega : W.natDegree = 0),
    coeff_C_mul, hm.coeff_natDegree, mul_one]

namespace Form

variable (F : Form d l q Z)

private lemma leading (x : R) :
    (F.polynomial x).det.natDegree ≤ d * l ∧
      (F.polynomial x).det.coeff (d * l) = cost d Z := by
  have h (i j) : (F.polynomial x i j).natDegree ≤ l := by
    rw [polynomial, Matrix.of_apply]
    apply (natDegree_sub_le ..).trans
    exact max_le (natDegree_C_mul_X_pow_le ..)
      (natDegree_sum_le_of_forall_le _ _ fun k _ =>
        (natDegree_C_mul_X_pow_le ..).trans k.isLt.le)
  have he (i j) : (F.polynomial x i j).coeff l = F.lead i j := by
    rw [polynomial, Matrix.of_apply, coeff_sub, finsetSum_coeff, sum_eq_zero,
      coeff_C_mul, coeff_X_pow_self, mul_one, sub_zero]
    exact fun k _ => coeff_eq_zero_of_natDegree_lt
      ((natDegree_C_mul_X_pow_le ..).trans_lt k.isLt)
  rw [← F.det_lead, Matrix.det_apply, Matrix.det_apply, finsetSum_coeff]
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro σ _
    apply (natDegree_smul_le ..).trans ((natDegree_prod_le ..).trans ?_)
    apply (sum_le_sum (fun i _ => h (σ i) i)).trans
    simp
  · refine sum_congr rfl fun σ _ => ?_
    have hprod := coeff_prod_of_natDegree_le univ (fun i => F.polynomial x (σ i) i)
      l (fun _ _ => h ..)
    simp only [he, card_univ, Fintype.card_fin] at hprod
    rw [coeff_smul, hprod]

def ray (x y : R) : Mat d R := (F.H x y).adjugate

lemma ray_scale (x y z) : F.ray (z * x) (z * y) =
    z ^ ((d - 1) * l) • F.ray x y := by
  rw [ray, ray, homogeneous, Matrix.adjugate_smul, Fintype.card_fin, pow_mul']

lemma ray_eval (x y a b) : ((F.polynomial x).adjugate a b).eval y = F.ray x y a b := by
  rw [ray, ← F.evaluates]
  exact congrArg (fun M => M a b) ((evalRingHom y).map_adjugate _)

variable [NeZero d] [IsDomain R]

lemma det (x : R) (hx : x ≠ 0) :
    (F.polynomial x).det =
      C (cost d Z) * rootsPoly (range (d * l)) (fun i => x * q ^ i) := by
  rw [← (F.leading x).2]
  convert! poly_eq (P := (F.polynomial x).det) (rootsPoly.monic ..) _ _ using 1
  · rw [rootsPoly.degree, card_range]
  · rw [rootsPoly.degree, card_range]
    exact (F.leading x).1
  apply rootsPoly.divides (fun i j ne => fun _ _ => mul_left_cancel₀
    (sub_ne_zero.mpr (fun he => F.inj.ne ne (mul_left_cancel₀ hx he))))
  intro j hj
  rw [← coe_evalRingHom, RingHom.map_det]
  change ((F.polynomial x).map _).det = 0
  rw [F.evaluates]
  have h := F.kernel x j (mem_range.mp hj)
  replace h := congrArg ((F.H x (x * q ^ j)).adjugate.mulVec) h
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h
  simpa [column] using congrFun h 0

lemma ray_det (x y : R) (hx : x ≠ 0) :
    (F.ray x y).det = (cost d Z * ∏ i ∈ range (d * l), (y - x * q ^ i)) ^ (d - 1) := by
  have h := (evalRingHom y).map_det (F.polynomial x)
  rw [F.det x hx, coe_evalRingHom, eval_mul, eval_C, rootsPoly.eval_at] at h
  rw [ray, Matrix.det_adjugate, ← F.evaluates, h, Fintype.card_fin]
  rfl

end Form
end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Hermite

/-!
## Column shear at source

Use the Hermite form modulo height, rather than at an analytic logarithm.
There, on one residue class of knots, the prescribed null column is
constant. We change input basis to start with this column; then the first
column of the form vanishes at all those knots. Factor it. After taking
adjugates, this gives data for horizontal bases.

Thus both determinant factors we need to estimate are explicit, without
any analytic division.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Hermite

open Polynomial Finset
open scoped Matrix

variable {R : Type*} [CommRing R] {l d : ℕ} [NeZero d]

lemma shear (A : Mat d R) (c : Fin d → R) (hc : c 0 = 1)
    (f b : R) (hf : IsLeftRegular f) (hb : A.det = b * f)
    (hv : ∀ i, f ∣ (A *ᵥ c) i) :
    ∃ T : Mat d R, T.det = b ^ (d - 1) ∧
      ∀ i j, f ∣ A.adjugate i j - c i * T 0 j := by
  let S := (1 : Mat d R).updateCol 0 c
  have hS : S.det = 1 := by
    simpa [S, hc, Matrix.one_apply] using Matrix.det_updateCol_sum (1 : Mat d R) 0 c
  choose v hv using hv
  let B := A.updateCol 0 v
  let D := Matrix.diagonal fun i : Fin d => if i = 0 then f else 1
  have fac : A * S = B * D := by
    rw [Matrix.mul_updateCol, Matrix.mul_one]
    unfold B D
    ext i j
    rw [Matrix.mul_diagonal, Matrix.updateCol_apply, Matrix.updateCol_apply]
    split
    · rw [hv, mul_comm]
    · rw [mul_one]
  refine ⟨B.adjugate, ?_, fun i j => ?_⟩
  · have h := congrArg Matrix.det fac
    have hd : D.det = f := by simp [D, Matrix.det_diagonal]
    rw [Matrix.det_mul, Matrix.det_mul, hd, hS, mul_one, hb, mul_comm, mul_comm _ f] at h
    rw [Matrix.det_adjugate, Fintype.card_fin, hf h]
  · have eq : A.adjugate = S * (D.adjugate * B.adjugate) := by
      rw [← Matrix.adjugate_mul_distrib, ← fac, Matrix.adjugate_mul_distrib,
        ← Matrix.mul_assoc, Matrix.mul_adjugate, hS, one_smul, Matrix.one_mul]
    have adj : D.adjugate = Matrix.diagonal fun i => if i = 0 then 1 else f := by
      rw [Matrix.adjugate_diagonal]
      congr 1
      funext i
      by_cases e : i = 0
      · simp [e]
      · simp [e, Ne.symm e]
    rw [eq, adj, Matrix.mul_apply, ← add_sum_erase _ _ (mem_univ (0 : Fin d)),
      Matrix.diagonal_mul, ite_eq_left rfl, one_mul,
      show S i 0 = c i from Matrix.updateCol_self, add_sub_cancel_left]
    refine dvd_sum fun k hk => dvd_mul_of_dvd_right ?_ _
    rw [Matrix.diagonal_mul, ite_eq_right (mem_erase.mp hk).1]
    exact dvd_mul_right ..

variable {q Z : R} {S : Type*} [CommRing S]

lemma Form.source [IsDomain R] (F : Form d l q Z) (g : R →+* S)
    (hg : Function.Surjective g) (x y : R) (hx : x ≠ 0)
    (hr : ∀ i j : ℕ, i ≠ j → IsLeftRegular (g (x * q ^ i) - g (x * q ^ j)))
    (u : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hu : ∀ j, P j → (j : S) = u) :
    ∃ T : Mat d R,
      g T.det = g ((cost d Z *
        ∏ j ∈ (range (d * l)).filter (¬ P ·), (y - x * q ^ j)) ^ (d - 1)) ∧
      ∀ i k, g (∏ j ∈ (range (d * l)).filter P, (y - x * q ^ j)) ∣
        g (F.ray x y i k - (u : R) ^ i.val * T 0 k) := by
  let s := range (d * l)
  let w (i : ℕ) := x * q ^ i
  let v := g ∘ w
  let A := (mapRingHom g).mapMatrix (F.polynomial x)
  have evalA (z : R) : A.map (evalRingHom (g z)) = (F.H x z).map g := by
    rw [← F.evaluates]
    ext i k
    exact eval_map_apply ..
  let f := rootsPoly (s.filter P) v
  let b := C (g (cost d Z)) * rootsPoly (s.filter (¬ P ·)) v
  have hb : A.det = b * f := by
    have h : mapRingHom g (rootsPoly s w) = rootsPoly s v := by
      simp [rootsPoly, v]
    unfold b f
    rw [← RingHom.map_det, F.det x hx, map_mul, h, coe_mapRingHom, map_C,
      mul_assoc, mul_comm (rootsPoly (s.filter (¬ P ·)) v)]
    simp only [rootsPoly, prod_filter_mul_prod_filter_not]
  let c := column d (u : S[X])
  have hv (i) : f ∣ (A *ᵥ c) i := by
    refine rootsPoly.divides hr (fun j hj => ?_)
    obtain ⟨jb, jp⟩ := mem_filter.mp hj
    have e : evalRingHom (v j) ∘ c = g ∘ column d (j : R) := by
      funext k
      simp only [Function.comp_apply, c, column, map_pow, map_natCast, hu j jp]
    rw [← coe_evalRingHom, RingHom.map_mulVec, e, show v j = g (x * q ^ j) from rfl,
      evalA, ← RingHom.map_mulVec,
      F.kernel _ _ (mem_range.mp jb), Pi.zero_apply, map_zero]
  obtain ⟨T, hd, hT⟩ := shear A c (by simp [c, column]) f b
    (rootsPoly.monic ..).isRegular.left hb hv
  let E := evalRingHom (g y)
  have hfac (s') : E (rootsPoly s' v) = g (∏ j ∈ s', (y - x * q ^ j)) := by
    simp [E, rootsPoly.eval_at, v, w]
  obtain ⟨L, hL⟩ : ∃ L, g.mapMatrix L = E.mapMatrix T := by
    choose a ha using fun i k => hg ((E.mapMatrix T) i k)
    exact ⟨Matrix.of a, Matrix.ext ha⟩
  refine ⟨L, ?_, fun i k => ?_⟩
  · rw [g.map_det, hL, ← E.map_det, hd]
    unfold b
    rw [map_pow, map_mul, hfac, map_pow, map_mul, coe_evalRingHom, eval_C]
  · have ha : E.mapMatrix A.adjugate = g.mapMatrix (F.ray x y) := by
      rw [Form.ray, E.map_adjugate, g.map_adjugate]
      exact congrArg Matrix.adjugate (evalA y)
    have ha' : E (A.adjugate i k) = g (F.ray x y i k) := congrArg (fun M => M i k) ha
    have ht : g (L 0 k) = E (T 0 k) := congrArg (fun M => M 0 k) hL
    have hc : E (c i) = g ((u : R) ^ i.val) := by
      simp only [c, column, map_pow, map_natCast]
    have hh := _root_.map_dvd E (hT i k)
    rw [hfac, map_sub, ha', map_mul, hc, ← ht, ← map_mul, ← map_sub] at hh
    exact hh

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Hermite
