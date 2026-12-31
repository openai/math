module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal.Canvas
public import OAI.ArithmeticGeometry.Langlands.PlusSt.RawFrame
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Evaluating a raw period frame

Basic algebraic identities including the monodromy correction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal

namespace Eval

open ArithmeticGeometry.Langlands

open FF PlusSt Polynomial Filter

variable [Theory] {p : ℕ} [Fact p.Prime] (a : RingB p)

abbrev evalAt : Poly p →ₐ[ℚ_[p]] RingB p :=
  aevalTower (AlgHom.id ..) a

variable {a}

private theorem eval_phi (ha : B.frob p _ a = p * a) (f : Poly p) :
    evalAt a (PlusSt.phi p f) = B.frob p _ (evalAt a f) := by
  induction f using Polynomial.induction_on with
  | C x =>
    rw [PlusSt.phi, aevalTower_C]
    change evalAt a (C _) = _
    rw [aevalTower_C, aevalTower_C]
    rfl
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | monomial n x h =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul]
    conv_rhs => rw [map_mul, map_mul]
    rw [h]
    congr 1
    rw [PlusSt.phi, aevalTower_X, map_mul, map_natCast, aevalTower_X, ha]

private theorem eval_hasse (f : Poly p) (k : ℕ) :
    (taylor a f).coeff k =
    (k.factorial : ℚ_[p])⁻¹ • evalAt a (diff p ^ k <| f) := by
  rw [taylor_coeff]
  change evalAt a (hasseDeriv k f) = _
  rw [Module.End.pow_apply]
  change _ = _ • evalAt a (derivative^[k] f)
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, map_nsmul,
    ← Nat.cast_smul_eq_nsmul ℚ_[p], inv_smul_smul₀ (by exact_mod_cast k.factorial_ne_zero)]

def term (b : RingB p) (k : ℕ) : RingB p := (k.factorial : ℚ_[p])⁻¹ • b ^ k

private theorem eval_auto (g : Gp p) (b : RingB p)
    (ha : B.galois _ g a + b = a + PlusSt.shift p g)
    (f : Poly p) :
    ∀ᶠ n in atTop, evalAt a (galois p g f) =
      ∑ k ∈ Finset.range n, term b k * B.galois _ g (evalAt a ((diff p ^ k) f)) := by
  have hf : evalAt a (galois p g f) = aevalTower (B.galois _ g) b (taylor a f) := by
    induction f using Polynomial.induction_on with
    | C x =>
      rw [galois, aevalTower_C, taylor_C]
      change evalAt a (C _) = _
      rw [aevalTower_C, aevalTower_C]
      rfl
    | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | monomial n x h =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul, h]
      conv_rhs => rw [taylor_mul, map_mul]
      congr 1
      rw [galois, aevalTower_X, map_add, aevalTower_X, aevalTower_C, taylor_X,
        map_add, aevalTower_X, aevalTower_C, add_comm b, ha]
      rfl
  filter_upwards [eventually_gt_atTop (taylor a f).natDegree] with n hn
  rw [hf, (taylor a f).as_sum_range_C_mul_X_pow' hn, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [term, map_mul, map_pow, aevalTower_C, aevalTower_X, eval_hasse, map_smul,
    smul_mul_assoc, mul_comm _ (b ^ k), smul_mul_assoc]

open TensorProduct

variable {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K]

abbrev atLog (a : RingB p) : (K ⊗[ℚ_[p]] Poly p) →ₐ[K] Canvas p K :=
  Algebra.TensorProduct.map (.id K K) (evalAt a)

private theorem at_tmul (x : K) (f : Poly p) :
    atLog a (x ⊗ₜ f) = x ⊗ₜ evalAt a f := by simp [atLog]

private theorem at_tL :
    atLog a (tL p K) = dye K (t ..) := by
  rw [tL, at_tmul, aevalTower_C]
  rfl

private theorem at_phi (ha : B.frob p _ a = p * a)
    (f : K ⊗[ℚ_[p]] Poly p) :
    atLog a (phiL p K f) = WReal.shift (B.frob p _).toAlgHom (atLog a f) := by
  induction f using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul x f =>
    rw [phiL, Algebra.TensorProduct.map_tmul, at_tmul, at_tmul, shift_tmul, eval_phi ha]
    rfl

private theorem diff_tmul (k : ℕ) (x : K) (f : Poly p) :
    (diffL p K ^ k) (x ⊗ₜ f) = x ⊗ₜ ((diff p ^ k) f) := by
  induction k <;> simp [*, pow_succ', diffL]

private theorem at_auto (g : Gp p) (b : RingB p)
    (ha : B.galois _ g a + b = a + PlusSt.shift p g)
    (f : K ⊗[ℚ_[p]] Poly p) :
    ∀ᶠ n in atTop, atLog a (galoisL p K g f) =
      ∑ k ∈ Finset.range n, dye K (term b k) *
        WReal.shift (B.galois _ g) (atLog a ((diffL p K ^ k) f)) := by
  induction f using TensorProduct.inductionOn with
  | add x y hx hy =>
    filter_upwards [hx, hy] with n hx hy
    simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy]
  | tmul x f =>
    filter_upwards [eval_auto g b ha f] with n hn
    rw [galoisL, Algebra.TensorProduct.map_tmul, at_tmul, hn, tmul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [diff_tmul, at_tmul, shift_tmul, show dye K (term b k) = 1 ⊗ₜ term b k from rfl,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rfl

open Matrix

variable {ι H : Type} [Fintype ι] [DecidableEq ι] {w : ℕ}
variable {j : H → Gp p} {F N : Matrix ι ι K} {ρ : H → Matrix ι ι K}
variable (r : RawFrame w F N j ρ)

abbrev dropAt (a : RingB p) :
    Matrix ι ι (K ⊗[ℚ_[p]] Poly p) →+* Matrix ι ι (Canvas p K) :=
  (atLog a).toRingHom.mapMatrix

private theorem drop_alg (X : Matrix ι ι K) :
    dropAt a (X.map (algebraMap K _)) = X.map (coat p) :=
  Matrix.ext fun _ _ => (atLog a).commutes _

private theorem drop_t (m : ℕ) :
    dropAt a ((tL p K ^ m) • (1 : Matrix ι ι (K ⊗[ℚ_[p]] Poly p))) = dye K (t p (Cp p) _ ^ m) • 1 := by
  refine Matrix.ext fun i j => ?_
  change atLog a ((tL p K ^ m) * (1 : Matrix ι ι (K ⊗[ℚ_[p]] Poly p)) i j) = dye K (t p (Cp p) _ ^ m) * _
  rw [map_mul, map_pow, at_tL, map_pow, Matrix.one_apply, Matrix.one_apply]
  simp [apply_ite (atLog a)]

theorem pq :
    dropAt a r.P * dropAt a r.Q = dye K (t p (Cp p) _ ^ w) • 1 := by
  rw [← map_mul, r.PQ, drop_t]

theorem qp :
    dropAt a r.Q * dropAt a r.P = dye K (t p (Cp p) _ ^ w) • 1 := by
  rw [← map_mul, r.QP, drop_t]

theorem frob (ha : B.frob p _ a = p * a) :
    (dropAt a r.P).map (WReal.shift (B.frob p _).toAlgHom) =
      F.map (coat p) * dropAt a r.P := by
  rw [← drop_alg (a := a), ← map_mul, ← r.phi_P]
  exact Matrix.ext fun _ _ => (at_phi ha _).symm

private theorem diff_pow (k : ℕ) :
    r.P.map (diffL p K ^ k) = (N ^ k).map (algebraMap K _) * r.P := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.map_one, one_mul]
    · rfl
    · exact _root_.map_zero _
    · exact _root_.map_one _
  | succ k ih =>
    rw [pow_succ']
    change (r.P.map (diffL p K ^ k)).map (diffL p K) = _
    rw [ih]
    conv_rhs => rw [pow_succ, Matrix.map_mul, mul_assoc, ← r.diff_P]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum,
      ← Algebra.smul_def, map_smul]

theorem galois_correction (i : H) (b : RingB p)
    (ha : B.galois _ (j i) a + b = a + PlusSt.shift p (j i))
    (l : ℕ) (hn : N ^ l = 0) :
    dropAt a r.P * (ρ i).map (coat p) =
      ∑ k : Fin l, dye K (term b k.val) • ((N ^ k.val).map (coat p) *
        (dropAt a r.P).map (WReal.shift (B.galois _ (j i)))) := by
  have he : ∀ᶠ n in atTop, dropAt a r.P * (ρ i).map (coat p) =
      ∑ k ∈ Finset.range n, dye K (term b k) • ((N ^ k).map (coat p) *
        (dropAt a r.P).map (WReal.shift (B.galois _ (j i)))) := by
    rw [← drop_alg (a := a), ← map_mul, ← r.galois_P]
    filter_upwards [eventually_all.mpr fun x =>
      eventually_all.mpr fun y => at_auto (j i) b ha (r.P x y)] with n he
    refine Matrix.ext fun x y => ?_
    rw [Matrix.sum_apply]
    refine (he x y).trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul]
    congr 1
    change ((dropAt a (r.P.map (diffL p K ^ k))).map (WReal.shift (B.galois _ (j i)))) x y = _
    rw [diff_pow, map_mul, drop_alg, Matrix.map_mul]
    rw [show ((N ^ k).map (coat p)).map (WReal.shift (B.galois _ (j i))) =
      (N ^ k).map (coat p) from Matrix.ext fun _ _ => shift_coat ..]
  obtain ⟨n, he, hl⟩ := (he.and (eventually_ge_atTop l)).exists
  rw [he, ← Finset.sum_range_add_sum_Ico _ hl, ← Fin.sum_univ_eq_sum_range,
    Finset.sum_eq_zero (s := Finset.Ico l n), add_zero]
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.mp hk).1
  simp [pow_add, hn]

end Eval
end OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal
