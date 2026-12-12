module

public import OAI.NumberTheory.Transcendence.MixedTate.LoopD.Drive
public import OAI.NumberTheory.Transcendence.MixedTate.LoopD.Qual
public import OAI.NumberTheory.Transcendence.MixedTate.CurveDrive
public import OAI.NumberTheory.Transcendence.MixedTate.CurveType
public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Transfer
import OAI.NumberTheory.Transcendence.MixedTate.Kalman.Exact
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Polynomial tests of the comparison matrix

We pass from linear readings in the contragredient polynomial representation
to arbitrary polynomial tests of the comparison matrix itself.

* Up to multinomial factors, a single integral vector in the polynomial
  representation encodes the monomials in entries of the inverse matrix.
* Qualitative rigidity then gives stability of **all** polynomial relations
  by the absolute Galois action (on the Betti side).
* The amplified lower bound similarly gives the linear hybrid measure, and
  in particular the quantitative conclusion needed for curve periods.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Matrix Groups MvPolynomial PolyAction Arith
open Real (exp log)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-! ## Trace vector -/

namespace Trace

def weight {σ : Type} (m : Mon σ d) : ℕ := m.val.multinomial

/-- Universal integral pulse, the coefficients of the truncated geometric
series of the trace. -/
def seed (ι : Type) [DecidableEq ι] (d : ℕ) : Mon (ι × ι) d → ℤ :=
  fun m => weight m * evalVec d (fun i => if i.1 = i.2 then 1 else 0) m

/-- Dual coordinates to read the evaluation of p from that pulse. -/
def test (d : ℕ) (p : MvPolynomial (ι × ι) qbar) (m : Mon (ι × ι) d) : qbar :=
  p.coeff m.val / weight m

variable {σ : Type}

lemma weight_dvd (m : Mon σ d) : weight m ∣ d.factorial := by
  refine dvd_trans ?_ (Nat.factorial_dvd_factorial m.le)
  rw [Finsupp.degree_apply, ← Nat.multinomial_spec, weight, Finsupp.multinomial_eq]
  exact dvd_mul_left ..

lemma weight_ne (m : Mon σ d) : weight m ≠ 0 :=
  ne_zero_of_dvd_ne_zero d.factorial_ne_zero (weight_dvd m)

section
variable [Fintype σ]

/-- Sum of the first powers (0 through d) of a linear form. -/
def series (d : ℕ) (x : σ → ℂ) : MvPolynomial σ ℂ :=
  ∑ n ∈ Finset.range (d + 1), (∑ i, x i • X i)^n

lemma degree_series (d : ℕ) (x : σ → ℂ) : (series d x).totalDegree ≤ d := by
  refine totalDegree_finsetSum_le fun n hn => (totalDegree_pow ..).trans ?_
  exact (Nat.mul_le_mul (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
    (totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le ..).trans (totalDegree_X ..).le)).trans
      (mul_one d).le

lemma coeffVec_series (x : σ → ℂ) (m : Mon σ d) :
    coeffVec d (series d x) m = weight m * evalVec d x m := by
  simp [series, coeffVec_apply, coeff_sum, coeff_linearCombination_X_pow_of_fintype,
    show m.val.sum (fun _ n => n) = m.val.degree from rfl, m.le, weight, evalVec]

end

lemma bind_series (g : GL ι ℂ) :
    bind₁ (affine (glCopies ι g).val 0)
      (series d (fun i => if i.1 = i.2 then 1 else 0)) =
    series d (fun i => g.val i.1 i.2) := by
  have tr : bind₁ (affine (glCopies ι g).val 0)
      (∑ i : ι × ι, (if i.1 = i.2 then (1:ℂ) else 0) • X i)
      = ∑ i : ι × ι, g.val i.1 i.2 • X i := by
    simp [Fintype.sum_prod_type, ite_smul]
    simp [affine, Fintype.sum_prod_type, glCopies_val_apply, smul_eq_C_mul, apply_ite C,
      ite_mul]
  simp_rw [series, map_sum, map_pow, tr]

/-- The key identity. Think of the variables `Xᵢⱼ` grouped by their first index,
so `glCopies` acts separately on each row. Substituting with the inverse
then sends the trace to the generic linear combination with coefficients the
matrix entries of the inverse. Looking at powers picks up all the monomials. -/
lemma rho_seed (g : GL ι ℂ) (m : Mon (ι × ι) d) :
    ((rho d g).val *ᵥ (fun k => (seed ι d k : ℂ))) m =
      weight m * evalVec d (fun i => g⁻¹.val i.1 i.2) m := by
  have h : (fun k => (seed ι d k : ℂ)) =
      coeffVec d (series d (fun i => if i.1 = i.2 then 1 else 0)) := by
    funext k
    rw [coeffVec_series, seed, Int.cast_mul, Int.cast_natCast]
    change _ * Int.castRingHom ℂ (evalVec ..) = _
    rw [map_evalVec]
    simp
  rw [h, rho_mulVec_coeffVec _ _ (degree_series ..), bind_series, coeffVec_series]

lemma reading_seed (p : MvPolynomial (ι × ι) qbar) (hp : p.totalDegree ≤ d)
    (g : GL ι ℂ) :
    reading (rho d g) (test d p) (seed ι d) = aeval (fun i => g⁻¹.val i.1 i.2) p := by
  refine Eq.trans ?_ (map_coeffVec_dotProduct (algebraMap qbar ℂ) _ hp)
  apply Finset.sum_congr rfl
  intro m _
  change algebraMap qbar ℂ (test d p m) * _ = _
  rw [rho_seed, test, map_div₀, map_natCast, ← mul_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (weight_ne m))]
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma test_mem (K : IntermediateField ℚ ℂ) (p : MvPolynomial (ι × ι) qbar)
    (hp : ∀ m, (↑(p.coeff m : qbar) : ℂ) ∈ K) (m : Mon (ι × ι) d) :
    (test d p m : ℂ) ∈ K := by
  change algebraMap qbar ℂ (test d p m) ∈ K
  rw [test, map_div₀, map_natCast]
  exact K.div_mem (hp _) (K.natCast_mem _)

private lemma factorial_le (n : ℕ) : (n.factorial : ℝ) ≤ 2 ^ (n ^ 2) := by
  have : n.factorial ≤ (2 ^ n)^n :=
    n.factorial_le_pow.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  rw [sq, pow_mul]
  exact_mod_cast this

lemma norm_seed (m : Mon (ι × ι) d) : ‖seed ι d m‖ ≤ 2 ^ (d ^ 2) := by
  rw [seed, norm_mul, evalVec_prod, norm_prod]
  have w : ‖(weight m : ℤ)‖ ≤ d.factorial := by
    rw [Int.norm_eq_abs, Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast Nat.le_of_dvd d.factorial_pos (weight_dvd m)
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (w.trans (factorial_le _))
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (by split <;> simp)

omit [DecidableEq ι] in
/-- Encoding a polynomial as a reader costs just the log of a factorial in
height: locally we budget the scalar 1/(d!), and at infinity also a numerator
of size at most d!. -/
lemma height_test (d : ℕ) (p : MvPolynomial (ι × ι) qbar) :
    affineHeight (test d p) ≤ affineHeight p.coeff + d^2 := by
  have hp : (Set.range p.coeff).Finite := (AddMonoidAlgebra.coeff p).finite_range
  let N : qbar := d.factorial
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  let charge (v : Emb qbar) :=
    v.logsAff p.coeff + v.arch (d^2) - log (v.abv N)
  have total : (Emb.mean qbar) charge = affineHeight p.coeff + d^2 := by
    unfold charge
    rw [Emb.mean_sub, Emb.mean_add, Emb.mean_logsAff hp, Emb.mean_arch,
      Emb.product_formula, sub_zero]
  have cast (v : Emb qbar) (n : ℕ) (hn : n ≤ d.factorial) :
      v.abv (n : qbar) ≤ exp (v.arch (d^2)) := by
    rw [← Int.cast_natCast]
    apply v.abv_intCast_le
    rw [Int.cast_natCast, Nat.abs_cast, ← Nat.cast_pow,
      ← mul_one (↑(d^2) : ℝ), Real.exp_nat_mul]
    exact (Nat.cast_le.mpr hn).trans ((factorial_le _).trans
      (pow_le_pow_left₀ (by norm_num) (by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1) _))
  rw [← total]
  apply Emb.affineHeight_le (Set.finite_range _)
  · exact ((Emb.light_logsAff hp).add (Emb.light_arch _)).sub (Emb.light_log _)
  · intro v
    exact sub_nonneg.mpr (((Real.log_le_iff_le_exp (v.abv.pos hN)).mpr
      (cast v d.factorial le_rfl)).trans (le_add_of_nonneg_left (v.logsAff_nonneg hp)))
  · intro v m
    obtain ⟨n, hn⟩ := weight_dvd m
    have le : n ≤ d.factorial :=
      Nat.le_of_dvd d.factorial_pos (dvd_of_mul_left_eq _ hn.symm)
    have prod : N = weight m * (n : qbar) := by simp [N, hn]
    have rwtest : test d p m = p.coeff m.val * n / N := by
      rw [test, div_eq_div_iff (Nat.cast_ne_zero.mpr (weight_ne m)) hN, prod,
        mul_assoc, mul_comm (n : qbar)]
    rw [rwtest]
    exact v.abv_div_le
      (v.abv_mul_le (v.abv_le_exp_logsAff hp m.val) (cast v n le)) N

end Trace

/-! ## Qualitative stability -/

variable {K : IntermediateField ℚ ℂ}

private abbrev ent (g : GL ι ℂ) : ι × ι → ℂ := fun i => g.val i.1 i.2

private lemma clear_inverse (p : MvPolynomial (ι × ι) K) :
    ∃ (n : ℕ) (q : MvPolynomial (ι × ι) K), ∀ g : GL ι ℂ,
      aeval (ent g) q = g.val.det ^ n * aeval (ent g⁻¹) p := by
  let Xmat : Matrix ι ι (MvPolynomial (ι × ι) K) := .of fun i j => X (i, j)
  have val (g : GL ι ℂ) : (aeval (ent g)).mapMatrix Xmat = g.val :=
    Matrix.ext fun i j => aeval_X (ent g) (i, j)
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p p' hp hp' =>
    obtain ⟨n,q,h⟩ := hp
    obtain ⟨n',q',h'⟩ := hp'
    refine ⟨n+n', q * Xmat.det ^ n' + q' * Xmat.det ^ n, fun g => ?_⟩
    simp only [map_add, map_mul, map_pow, AlgHom.map_det, val, h, h', pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨n,q,h⟩ := hp
    refine ⟨n+1, q * Xmat.adjugate i.1 i.2, fun g => ?_⟩
    have adj : (aeval (ent g)).mapMatrix Xmat.adjugate = g.val.det • g⁻¹.val := by
      rw [AlgHom.map_adjugate, val]
      simpa [_root_.mul_assoc] using congrArg (· * g⁻¹.val) (adjugate_mul g.val)
    have adj' : aeval (ent g) (Xmat.adjugate i.1 i.2) = g.val.det * ent g⁻¹ i :=
      congrArg (fun M => M i.1 i.2) adj
    rw [map_mul, h, map_mul, adj', aeval_X, pow_succ]
    exact mul_mul_mul_comm ..

variable [NumberField K]

/-- Turn a polynomial vanishing test into a reading vanishing test. -/
private lemma realize (p : MvPolynomial (ι × ι) K) :
    ∃ (d : ℕ) (f : Mon (ι × ι) d → qbar) (e : Mon (ι × ι) d → ℤ),
      (∀ m, (f m : ℂ) ∈ K) ∧ ∀ g : GL ι ℂ,
        (reading (rho d g) f e = 0 ↔ aeval (ent g) p = 0) := by
  obtain ⟨n, q, hq⟩ := clear_inverse p
  let ιK := (IntermediateField.inclusion (show K ≤ qbar from le_algebraicClosure _ _ _)).toRingHom
  let r := MvPolynomial.map ιK q
  refine ⟨_, Trace.test r.totalDegree r, Trace.seed ι r.totalDegree,
    Trace.test_mem K _ (fun m => ?_), fun g => ?_⟩
  · unfold r
    rw [coeff_map_apply]
    exact (q.coeff m).property
  · have val : aeval (ent g⁻¹) r = aeval (ent g⁻¹) q :=
      eval₂Hom_map_hom ιK _ (algebraMap qbar ℂ) _
    rw [Trace.reading_seed _ le_rfl, show (fun i => g⁻¹.val i.1 i.2) = ent g⁻¹ from rfl,
      val, hq, inv_inv, mul_eq_zero_iff_left (pow_ne_zero n (g⁻¹).det_ne_zero)]

open MixedTate.Kalman

/-- Qualitative transfer. `rigid_exact` gives the stability of the vanishing
of any reading. The realization above expresses the vanishing of any polynomial
as the vanishing of a reading in a suitable degree, uniformly on the group. -/
theorem DQual.assemblyStep (h : DRigid) : DQual := by
  intro K _ ι _ _ V hv hc q hq p φ σ
  obtain ⟨d, f, e, hf, van⟩ := realize q
  have gal_eq (n : ℕ) [NeZero n] :
      (GeneralLinearGroup.map (ZHat.mod n)).comp ((rho d).comp V.gal)
      = (rho d).comp (V.galMod n) :=
    MonoidHom.ext fun _ => map_rho ..
  apply (van _).mp
  rw [map_mul, ← map_rho]
  exact rigid_exact p _ ((rho d).comp V.gal)
    (by simpa only [gal_eq] using h K ι V hv hc d p)
    f hf e ((van V.P).mpr hq) φ σ

/-! ## Quantitative estimate

We pick the parameters of the test for evaluating a polynomial of degree ≤ J and
coefficient field degree ≤ 2^J: d is J rounded up, s is a large power of d+2.
Thus s dominates the threshold to use the amplified lower bound, the dimension
cost associated to recovery of the evaluation (monomial count), the log of the
joint field degree (including base field), and the factorial loss above. Finally
rewrite the precision at scale s as a linear hybrid bound.
-/

omit [DecidableEq ι] [NumberField K] in
private lemma exponent (b c : ℕ) :
    ∃ a : ℕ, ∀ d : ℕ,
      let s := (d+2)^a
      (d+2)^c ≤ s ∧ Fintype.card (Mon (ι × ι) d) ^ 2 ≤ s ∧
      b * 2 ^ d ≤ 2 ^ s ∧ (d+2)^2 ≤ s := by
  refine ⟨c + Fintype.card (ι × ι) * 2 + b + 2, fun d => ?_⟩
  intro s
  refine ⟨Nat.pow_le_pow_right (by omega) (by omega), ?_, ?_,
    Nat.pow_le_pow_right (by omega) (by omega)⟩
  · refine (Nat.pow_le_pow_left (Mon.card_le ..) 2).trans ?_
    rw [← pow_mul]
    unfold s
    gcongr <;> omega
  · calc
      _ ≤ 2 ^ b * 2 ^ d := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ ≤ _ := by
        rw [← pow_add]
        apply Nat.pow_le_pow_right (by omega)
        calc
          _ ≤ (b+1) * (d+2) := by nlinarith
          _ ≤ (d+2)^b * (d+2) := Nat.mul_le_mul_right _
            (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) b))
          _ ≤ s := by
            rw [← pow_succ]
            exact Nat.pow_le_pow_right (by omega) (by omega)

omit [Fintype ι] [DecidableEq ι] in
private lemma field_budget (p : MvPolynomial (ι × ι) qbar) :
    ∃ L : IntermediateField ℚ ℂ,
      NumberField L ∧ K ≤ L ∧
      Module.finrank ℚ L ≤ Module.finrank ℚ K * jointDegree p.coeff ∧
      (∀ m, algebraMap qbar ℂ (p.coeff m) ∈ L) := by
  let x m := algebraMap qbar ℂ (p.coeff m)
  have eq : jointDegree x = jointDegree p.coeff := jointDegree_map _ _
  have : NumberField (jointField x) :=
    jointDegree_pos_iff.mp (eq.symm ▸ jointDegree_pos (AddMonoidAlgebra.coeff p).finite_range)
  refine ⟨K ⊔ jointField x, ?_, le_sup_left, ?_,
    fun m => (le_sup_right (a := K)) (mem_jointField x m)⟩
  · exact @NumberField.mk _ _ _ inferInstance
  · rw [← eq]
    exact IntermediateField.finrank_sup_le _ _

private lemma precision_budget (a : ℕ) :
    ∃ C : ℝ, ∀ (J : ℝ), 2 ≤ J →
      let s := (⌈J⌉₊+2)^a
      precision s * s ≤ log 2 * 2 ^ (J ^ C) := by
  simp -zeta only [precision_def]
  have hn : 1 ≤ (30000 : ℕ) := by decide
  generalize 30000 = n at *
  refine ⟨↑(3 + 3*a*n : ℕ), fun J hJ => ?_⟩
  intro s
  rw [Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
  have j0 : 0 ≤ J := by linarith
  have u : 1 ≤ (s : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have bound : (s : ℝ) ≤ J ^ (3*a) := by
    rw [pow_mul]
    unfold s
    push_cast
    apply pow_le_pow_left₀ (by positivity)
    have : 2^2 ≤ J^2 := by gcongr
    nlinarith [Nat.ceil_lt_add_one j0]
  have l : (1/2:ℝ) ≤ log 2 :=
    (show (1/2:ℝ) = 1 - 2⁻¹ by norm_num).trans_le (Real.one_sub_inv_le_log_of_pos (by norm_num))
  have L : (s : ℝ) ≤ log 2 * exp (2*s) :=
    calc
      (s : ℝ) ≤ (1/2) * exp (2*s) := by linarith [Real.add_one_le_exp (2*s)]
      _ ≤ _ := mul_le_mul_of_nonneg_right l (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left L (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply Real.exp_le_exp.mpr
  rw [pow_add, pow_mul _ (3*a), ← mul_assoc]
  have w : (3:ℝ) ≤ log 2 * J^3 :=
    (show (3:ℝ) ≤ (1/2) * 2^3 by norm_num).trans (by gcongr)
  have v : (s : ℝ) ≤ (s : ℝ)^n := le_self_pow₀ u (by omega)
  calc
    _ ≤ 3 * (s : ℝ)^n := by linarith
    _ ≤ _ := mul_le_mul w (pow_le_pow_left₀ (by positivity) bound _) (by positivity)
      ((show (0:ℝ) ≤ 3 by norm_num).trans w)

/-- The entries of the inverse comparison matrix have a linear hybrid
measure whenever the vertex is ready with quantitative thresholds. -/
theorem DAmp.measure (h : DAmp) (V : Drive.Vertex K ι)
    (hv : V.Ready True) (hc : Continuous V.gal) :
    HasLinearHybridMeasure (fun i : ι × ι => V.P⁻¹.val i.1 i.2) := by
  obtain ⟨c, hc⟩ := h K ι V True hv hc
  obtain ⟨a, ha⟩ := exponent (ι := ι) (Module.finrank ℚ K) c
  obtain ⟨C, hC⟩ := precision_budget a
  refine ⟨C, fun J hJ p hp hj hne => ?_⟩
  let d := ⌈J⌉₊
  let s := (d+2)^a
  have jd : J ≤ d := Nat.le_ceil _
  have hdeg : p.totalDegree ≤ d := Nat.cast_le.mp (hp.trans jd)
  have hfield : jointDegree p.coeff ≤ 2 ^ d := by
    have : (jointDegree p.coeff : ℝ) ≤ 2 ^ d := hj.trans (by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) jd)
    exact_mod_cast this
  obtain ⟨hcost, hdim, hcap, hs⟩ := ha d
  have hds : d^2 ≤ s := (Nat.pow_le_pow_left (Nat.le_add_right ..) _).trans hs
  obtain ⟨L, hL, kle, ldeg, mem⟩ := field_budget (K := K) p
  let H := 1 + affineHeight p.coeff
  have hH : 1 ≤ H := le_add_of_nonneg_right (affineHeight_nonneg _)
  have s1 : (1 : ℝ) ≤ s := by exact_mod_cast (Nat.one_le_pow _ _ (by omega)).trans hs

  have adm : Admissible s L (s * H) (Trace.test d p) (Trace.seed ι d) := by
    refine ⟨hdim, ldeg.trans ((Nat.mul_le_mul_left _ hfield).trans hcap),
      one_le_mul_of_one_le_of_one_le s1 hH, Trace.test_mem L p mem, ?_, fun m => ?_⟩
    · refine (Trace.height_test d p).trans ?_
      rw [add_comm, show H = 1 + _ from rfl, mul_add, mul_one]
      exact add_le_add (by exact_mod_cast hds) (le_mul_of_one_le_left (affineHeight_nonneg _) s1)
    · exact (Trace.norm_seed m).trans (pow_le_pow_right₀ (by norm_num) hds)

  obtain ⟨B, _, hB, lower⟩ := hc d s hcost
  rw [← Trace.reading_seed p hdeg] at hne ⊢
  refine le_trans ?_ (lower _ ((hB trivial).le.trans adm.height_ge) L kle _ _ adm hne).le
  rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp, neg_mul, mul_neg,
    neg_le_neg_iff, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC J hJ) (zero_le_one.trans hH)

theorem DAmp.matrixField [HybridTransfer] (h : DAmp) (V : Drive.Vertex K ι)
    (hv : V.Ready True) (hc : Continuous V.gal) :
    LinearHybridDiophantineType (matrixField qbar V.P) := by
  rw [← matrixField_inv]
  exact (h.measure V hv hc).type_adjoin

end OAI.NumberTheory.Transcendence.LoopD

namespace OAI.NumberTheory.Transcendence.MixedTate

theorem CurveType.assemblyStep [Arith.HybridTransfer]
    (h : LoopD.DAmp) (hw : CurveDriveSpec) : CurveType := by
  intro α _ x hx
  obtain ⟨_, _, _, _, _, V, hv, hc, mem⟩ := hw α x hx
  exact h.matrixField V hv hc α x mem

end OAI.NumberTheory.Transcendence.MixedTate
