module

public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Jet recursion for peak symbols

For a polynomial request `r` in Lie-dual variables and chart polynomial `f`,
evaluate `r(D)f` by symmetric ordering. Use Euler recursion with an extra
homogenizing variable implementing identity. This needs no commutation
proof on representatives. The unnormalized jet is scaled by `d!`.
All operations then use sums, products and differentiation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport.PeakDrive

open MvPolynomial

variable {ι J R S : Type} [Fintype ι] [Fintype J] [Field R] [Field S]

namespace Jet

/-! ### Homogeneous lowering -/

def lower (d : ℕ) : Option ι → Module.End R (MvPolynomial ι R)
  | some i => (pderiv i).toLinearMap
  | none =>
    { toFun r := d • r - ∑ i, X i * pderiv i r
      map_add' := by
        intro a b; simp only [smul_add, map_add, mul_add, Finset.sum_add_distrib]
        abel
      map_smul' := by
        intro c a; simp only [Derivation.map_smul, mul_smul_comm _ (X _), ← Finset.smul_sum]
        rw [smul_comm, ← smul_sub]
        rfl }

lemma lower_none (d) (r : MvPolynomial ι R) :
    lower d none r = d • r - ∑ i, X i * pderiv i r := rfl

lemma lower_some (d i) (r : MvPolynomial ι R) :
    lower d (some i) r = pderiv i r := rfl

private lemma coeff_euler (r : MvPolynomial ι R) (e) :
    coeff e (∑ i, X i * pderiv i r) = e.degree • coeff e r := by
  classical
  induction r using MvPolynomial.induction_on' with
  | add a b ha hb =>
    simp only [map_add, mul_add, Finset.sum_add_distrib, coeff_add_apply, ha,hb,smul_add]
  | monomial m c =>
    simp only [X_mul_pderiv_monomial, ← Finset.sum_smul, coeff_smul, coeff_monomial]
    split
    · subst e
      rw [show m.degree = ∑ i, m i from m.sum_fintype (fun _ n => n) (fun _ => rfl)]
    · simp

/-- Any nonzero coefficient is a small integral multiple of a source coefficient. -/
lemma coeff_lower {d} (i : Option ι) {r : MvPolynomial ι R} (hr : r.totalDegree ≤ d)
    {e} (he : coeff e (lower d i r) ≠ 0) :
    e.degree < d ∧ ∃ (k : ℕ) (_ : k ≤ d) (m : ι →₀ ℕ),
      coeff e (lower d i r) = (k : R) * coeff m r := by
  cases i with
  | none =>
    rw [lower_none, coeff_sub_apply, coeff_euler, coeff_smul_apply] at he ⊢
    have hn : coeff e r ≠ 0 := fun h => he (by rw [h]; simp)
    have hd := (degree_le_totalDegree (mem_support_iff.mpr hn)).trans hr
    refine ⟨hd.lt_of_ne (fun h => he (by rw [h, sub_self])),
      d-e.degree, Nat.sub_le .., e, ?_⟩
    rw [Nat.cast_sub hd, sub_mul, nsmul_eq_mul, nsmul_eq_mul]
  | some i =>
    have hc : coeff e (pderiv i r) = coeff (e + Finsupp.single i 1) r * (e i + 1) :=
      coeff_pderiv (i := i) r e
    rw [lower_some, hc] at he ⊢
    have hd := (degree_le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul he))).trans hr
    rw [map_add, Finsupp.degree_single] at hd
    exact ⟨hd,e i + 1,(Nat.add_le_add_right (Finsupp.le_degree i e) _).trans hd,
      _, by rw [mul_comm, Nat.cast_add, Nat.cast_one]⟩

lemma degree_lower {d} (i : Option ι) {r : MvPolynomial ι R} (hr : r.totalDegree ≤ d+1) :
    (lower (d+1) i r).totalDegree ≤ d :=
  totalDegree_le_iff.mpr fun _ he => Nat.lt_succ_iff.mp
    (coeff_lower i hr (mem_support_iff.mp he)).1

def pad {A : Type} [One A] (x : ι → A) : Option ι → A
  | none => 1
  | some i => x i

lemma sum_lower (d) (r : MvPolynomial ι R) (x : ι → R) :
    ∑ i, pad x i * eval x (lower d i r) = (d : R) * eval x r := by
  simp [Fintype.sum_option, pad, lower_none,lower_some]

lemma lower_map (d) (i : Option ι) (σ : R →+* S) (r : MvPolynomial ι R) :
    lower d i (r.map σ) = (lower d i r).map σ := by
  cases i <;> simp [lower_none, lower_some, pderiv_map]

/-! ### Coordinate polynomial differentiation -/

end Jet

/-- Chart presentation of the tangent directions indexed by ι.
No assumptions here on geometric realizability. -/
abbrev Table (ι J R : Type) [Field R] := ι → J → MvPolynomial J R

def mapTable (σ : R →+* S) (D : Table ι J R) : Table ι J S :=
  fun i j => (D i j).map σ

omit [Fintype ι] [Fintype J] in
lemma mapTable_map {T : Type} [Field T] (σ : R →+* S) (τ : S →+* T)
    (D : Table ι J R) :
    mapTable τ (mapTable σ D) = mapTable (τ.comp σ) D := by
  funext i j; exact map_map _ _ _

variable (D : Table ι J R)

/-- Vector fields. -/
def diff (i : ι) : Derivation R (MvPolynomial J R) (MvPolynomial J R) :=
  ∑ j, D i j • pderiv j

omit [Fintype ι] in
lemma diff_apply (i : ι) (f : MvPolynomial J R) :
    diff D i f = ∑ j, D i j * pderiv j f := by
  rw [diff, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

omit [Fintype ι] in
lemma diff_X (i j) : diff D i (X j) = D i j := by
  classical
  simp [diff_apply, Pi.single_apply]

/-- Vector fields + identity. -/
def act : Option ι → Module.End R (MvPolynomial J R)
  | some i => (diff D i).toLinearMap
  | none => LinearMap.id


section
omit [Fintype ι]
lemma act_some (i) (f : MvPolynomial J R) : act D (some i) f = diff D i f := rfl
lemma act_none (f : MvPolynomial J R) : act D none f = f := rfl

lemma act_map (σ : R →+* S) (i) (f : MvPolynomial J R) :
    act (mapTable σ D) i (f.map σ) = (act D i f).map σ := by
  cases i with
  | none => rfl
  | some i => simp [act_some, diff_apply, pderiv_map, mapTable]
end

namespace Jet
variable (x : J → R) (d : ℕ)

/-- Unnormalized jet. -/
def raw : ℕ → MvPolynomial ι R →ₗ[R] MvPolynomial J R →ₗ[R] R
  | 0 => (LinearMap.lsmul R R).compl₁₂ (aeval 0).toLinearMap (aeval x).toLinearMap
  | d+1 => ∑ i, (raw d).compl₁₂ (lower (d+1) i) (act D i)

lemma raw_zero (r f) :
    raw D x 0 r f = eval 0 r * eval x f := rfl

lemma raw_succ (r f) :
    raw D x (d+1) r f = ∑ i, raw D x d (lower (d+1) i r) (act D i f) := by
  simp [raw,LinearMap.sum_apply]

/-- Normalized jet. -/
def jet : MvPolynomial ι R →ₗ[R] MvPolynomial J R →ₗ[R] R :=
  (d.factorial : R)⁻¹ • raw D x d

lemma jet_apply (r f) :
    jet D x d r f = (d.factorial : R)⁻¹ * raw D x d r f := rfl

lemma map_raw (σ : R →+* S) (r f) :
    σ (raw D x d r f) =
      raw (mapTable σ D) (σ ∘ x) d (r.map σ) (f.map σ) := by
  induction d generalizing r f with
  | zero =>
    rw [raw_zero,raw_zero,map_mul,map_eval,map_eval,show σ ∘ (0 : ι → R) = 0 from funext fun _ => σ.map_zero]
  | succ d ih =>
    simp only [raw_succ,map_sum,ih,lower_map,act_map]

lemma map_jet (σ : R →+* S) (r f) :
    σ (jet D x d r f) =
      jet (mapTable σ D) (σ ∘ x) d (r.map σ) (f.map σ) := by
  simp only [jet_apply,map_mul,map_inv₀,map_natCast,map_raw]

/-! ### Linear covariance -/

open PolyAction

/-- Change of variables inducing corresponding tangent transformation. -/
abbrev turn (T : Matrix ι ι R) := bind₁ (affine T 0)

variable (T : Matrix ι ι R)

lemma eval_zero_turn (r) : eval 0 (turn T r) = eval 0 r := by
  refine (eval₂Hom_bind₁ (RingHom.id R) 0 (affine T 0) r).trans ?_
  change eval (fun i => eval 0 (affine T 0 i)) _ = _
  simp only [eval_affine,Matrix.mulVec_zero,add_zero]

lemma pderiv_turn (i) (r) :
    pderiv i (turn T r) = ∑ j, T j i • turn T (pderiv j r) := by
  classical
  induction r using MvPolynomial.induction_on with
  | C => simp [turn]
  | add a b ha hb => simp only [map_add,ha,hb,smul_add,Finset.sum_add_distrib]
  | mul_X a j ha =>
    have h : pderiv i (turn T (X j)) = C (T j i) := by
      simp [turn,affine,Pi.single_apply]
    rw [map_mul,pderiv_mul,ha,h,Finset.sum_mul]
    simp only [pderiv_mul,map_add,map_mul,smul_add,Finset.sum_add_distrib,smul_mul_assoc]
    congr 1
    simp [Pi.single_apply, mul_comm (turn T a) (C _),C_mul']

lemma lower_turn_none (r) :
    lower d none (turn T r) = turn T (lower d none r) := by
  simp only [lower_none,pderiv_turn,map_sub,map_nsmul,map_sum,map_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [turn, affine, C_mul', Finset.sum_mul]

def turnedAct : Option ι → Module.End R (MvPolynomial J R)
  | some i => ∑ j, T i j • (diff D j).toLinearMap
  | none => LinearMap.id

lemma turnedAct_some (i f) :
    turnedAct D T (some i) f = ∑ j, T i j • diff D j f := by
  rw [turnedAct, LinearMap.sum_apply]
  rfl

lemma turnedAct_none (f) : turnedAct D T none f = f := rfl

/-- Recursion with linear change of variables. -/
lemma raw_turn_succ (r f) :
    raw D x (d+1) (turn T r) f =
      ∑ i, raw D x d (turn T (lower (d+1) i r)) (turnedAct D T i f) := by
  rw [raw_succ]
  simp only [Fintype.sum_option, lower_turn_none, act_none, turnedAct_none, lower_some,
    pderiv_turn, turnedAct_some, act_some, map_sum,map_smul,
    LinearMap.sum_apply,LinearMap.smul_apply]
  rw [Finset.sum_comm]

end Jet

end OAI.NumberTheory.Transcendence.Exponential.Transport.PeakDrive
