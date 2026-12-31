module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.RawToW
public import OAI.ArithmeticGeometry.Langlands.FF.Theta
public import OAI.ArithmeticGeometry.Langlands.FF.Witt
public import OAI.ArithmeticGeometry.Langlands.Adic.AxTransport
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal.Recipe
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal.Eval
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal.StockRep

/-!
# The raw-to-W bridge

We first evaluate both raw matrices at the ratio-log; these satisfy
exact identities over the annulus algebra. We normalize by scalar
powers of p to get the required Gauss depth, hence a stock.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal

open ArithmeticGeometry.Langlands

open FF Matrix

variable [Theory] {P : Spread} {S : Sheet P.E (AbsGal P.F) P.d}
  [NormedAlgebra ℚ_[P.p] S.K]

private lemma zero_shift (x : R P S) : shift (sigma P 0) x = x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, hx, hy]
  | tmul => rw [shift_tmul, sigma]; simp [B.phi_zero]

private lemma add_shift (x : R P S) (n m : ℕ) :
    shift (sigma P (n + m)) x = shift (sigma P n) (shift (sigma P m) x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul =>
    rw [shift_tmul, shift_tmul, shift_tmul, sigma, sigma, sigma, B.phi_phi]
    simp only [Nat.cast_add]

private lemma iterate (U : M P S) (F : BoxMat P.d S.K)
    (h : act P S (sigma P 1) U = (coat P.p).mapMatrix F * U)
    (n : ℕ) :
    act P S (sigma P n) U = (coat P.p).mapMatrix (F ^ n) * U := by
  induction n with
  | zero =>
    rw [pow_zero, map_one, one_mul]
    exact Matrix.ext fun i j => zero_shift _
  | succ n ih =>
    rw [show act P S (sigma P (n + 1)) U =
          act P S (sigma P n) (act P S (sigma P 1) U) from
        Matrix.ext fun _ _ => add_shift ..,
      h, map_mul, ih, pow_succ', map_mul, mul_assoc]
    congr 1
    exact Matrix.ext fun _ _ => shift_coat ..

private lemma term (k e : ℕ) (u : ℤ_[P.p]) :
    dye S.K (Eval.term (((e : ℚ_[P.p]) * u) • tau P.p) k) =
      kappa P S u ^ k * dye S.K (coeff P.p e k) := by
  have h : kappa P S u = dye S.K (algebraMap ℚ_[P.p] (RingB P.p) u) := by
    trans algebraMap ℚ_[P.p] (R P S) u
    · exact (Algebra.TensorProduct.includeLeft : S.K →ₐ[ℚ_[P.p]] R P S).commutes _
    · exact (Algebra.TensorProduct.includeRight : RingB P.p →ₐ[ℚ_[P.p]] R P S).commutes _ |>.symm
  rw [h, ← map_pow, ← map_mul]
  congr 1
  rw [Eval.term, coeff, Algebra.smul_def ((e : ℚ_[P.p]) * _), map_mul,
    map_natCast, mul_comm (e : RingB P.p), mul_assoc, mul_pow, ← mul_smul_comm]

private lemma act_smul (g : RingB P.p →ₐ[ℚ_[P.p]] RingB P.p) (m : ℕ) (x : M P S) :
    act P S g ((P.p : R P S) ^ m • x) = (P.p : R P S) ^ m • act P S g x := by
  refine Matrix.ext fun i j => ?_
  change shift g ((P.p : R P S) ^ m * _) = _
  rw [map_mul, map_pow, map_natCast]
  rfl

private lemma scaled_prod (U V : M P S) (x : RingB P.p)
    (h : U * V = dye S.K x • 1) (m : ℕ) :
    ((P.p : R P S) ^ m • U) * ((P.p : R P S) ^ m • V) =
      dye S.K ((P.p : RingB P.p) ^ (m + m) * x) • 1 := by
  rw [smul_mul_assoc, mul_smul_comm, h, smul_smul, smul_smul,
    map_mul, map_pow, map_natCast, pow_add]

variable {w : ℕ} {F : BoxMat P.d S.K}
variable (r : PlusSt.RawFrame w F (S.ι.mapMatrix S.N) P.base.galMap
  (fun g => S.ι.mapMatrix (S.A (P.loc.galMap g))))

private lemma galois {e : ℕ} (i : AbsGal P.L) (u : ℤ_[P.p]) (a : RingB P.p)
    (ha : B.galois _ (P.base.galMap i) a + ((e : ℚ_[P.p]) * u) • tau P.p =
      a + PlusSt.shift P.p (P.base.galMap i))
    (m l : ℕ) (hl : P.d ≤ l) :
    let U := (P.p : R P S) ^ m • Eval.dropAt a r.P
    U * io P S (S.A (P.loc.galMap i)) =
      ∑ k : Fin l, (kappa P S u ^ k.val) •
        (dye S.K (coeff P.p e k.val) • (io P S S.N ^ k.val * twist P S (P.base.galMap i) U)) := by
  have hn : S.ι.mapMatrix S.N ^ l = 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [← map_pow, pow_add, S.N_nil, zero_mul, map_zero]
  have h := Eval.galois_correction r i _ ha l hn
  change Eval.dropAt a r.P * io P S (S.A (P.loc.galMap i)) = _ at h
  dsimp only
  rw [smul_mul_assoc, h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [term, smul_comm, twist, act_smul, mul_smul_comm, smul_smul (kappa P S u ^ _)]
  rw [← map_pow _ S.N, ← map_pow _ S.N]
  rfl

variable [Theta] [TLaws] [WittData]
open Filter

include r in
private theorem exists_stock (hF : F ^ P.f = S.ι.mapMatrix S.Φ)
    {z : C P} {e : ℕ} (he : 0 < e) (hz : Depth P.p z (1 / e))
    (hf : ∀ i, P.base.galMap i • z.sharp = z.sharp) :
    Nonempty (Stock P S z) := by
  obtain ⟨a, ha, hg⟩ := eval_point he hz hf
  obtain ⟨m, hm, du, dv⟩ := ((eventually_ge_atTop 1).and
    ((Dim.scale (Eval.dropAt a r.P) (1/2) 1).and
     (Dim.scale (Eval.dropAt a r.Q) 1 1))).exists
  refine ⟨{
    U := _
    V := _
    delta := (P.p : RingB P.p) ^ (m + m) * tau P.p ^ w
    c := coeff P.p e
    du := du
    dv := dv
    dd := ?_
    dc := fun _ => high_coeff e
    td := ((thin_nat (Fact.out : P.p.Prime).pos).pow _).mul (thin_tau.pow _)
    tc := by rw [coeff_one]; exact (thin_nat he).mul thin_tau
    c0 := coeff_zero e
    right := scaled_prod _ _ _ (Eval.pq r) _
    left := scaled_prod _ _ _ (Eval.qp r) _
    phi := ?_
    galois := fun i => galois r i _ a (hg i) _
  }⟩
  · refine ((Adic.level_p.high.pow _).mul (high_tau.pow _)).mono ?_
    exact_mod_cast (by omega : 1 ≤ (m+m) * 1 + w * 1)
  · intro j
    rw [act_smul, iterate _ F (Eval.frob r ha), pow_mul, hF, mul_smul_comm, ← map_pow]
    rfl

public theorem rawToW [Adic.AxTransport] : RawToW where
  periods P S h z e he hz hf := by
    obtain ⟨_, _, _, hF, ⟨r⟩⟩ := h
    obtain ⟨s⟩ := exists_stock r hF he hz hf
    exact s.periods hz.ne_zero hf

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal
