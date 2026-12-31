module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Kernel.Glue

/-!
# Moving templates via regular kernels
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands

open FF Sen.CC Finset
open scoped Analysis.Langlands.MNA

variable [Theory] {p : ℕ} [Fact p.Prime] {b : Band p}
  {d : Type}

def trivialFrame (b : Band p) : Frame b Unit where
  B := 1
  Binv := 1
  B_mul := one_mul _
  Binv_mul := one_mul _
  U k := if k = 0 then 1 else 0
  U_zero := ite_eq_left rfl

lemma trivial_matching : Matching (b := b) (d := Unit) 1 (trivialFrame b) := by
  constructor
  · intro N
    refine ⟨1,zero_lt_one,1,zero_lt_one,fun g _ => ?_⟩
    have g1 : g • (1 : Matrix Unit Unit b.R) = 1 := by ext; simp
    cases N <;> simp [trivialFrame, g1]
  · intro N
    refine ⟨1,zero_lt_one,Filter.Eventually.of_forall fun v ψ _ => ?_⟩
    have et (i) : ((trivialFrame b).transport ψ i).map b.phi =
        ((trivialFrame b).transport ψ i).map b.res := by
      by_cases h : i = 0 <;> simp [Frame.transport, trivialFrame, h]
    simp [et]

namespace Template

variable (P : Template p d) {r n N : ℕ}

lemma sum_eq {M : Type} [AddCommMonoid M] [Module ℚ_[p] M]
    (h : P.L ≤ N) (x : ℚ_[p]) (y : M) :
    (∑ k ∈ range (N+1), x^k • P.q k • y) = P.value x • y := by
  rw [value, sum_smul]
  simp_rw [smul_smul]
  symm
  refine sum_subset (range_mono (by omega)) fun i _ hi => ?_
  rw [mem_range] at hi
  rw [P.low.2 _ (by omega), mul_zero, zero_smul]

variable [Theta] [TLaws]

def scalarKernel (b : Band p) (N : ℕ) : Kernel (trivialFrame b) P.w N where
  M k := Matrix.of fun _ _ => P.q k • P.θ
  eig _ _ _ := P.eig.smul _
  splits i k _ := by
    rw [sum_range_succ']
    simp [trivialFrame]
    intro a j
    change _ ∣ sheet b.I i (P.q k • P.θ)
    by_cases h : k ≤ P.L
    · rw [map_smul, Algebra.smul_def]
      apply dvd_mul_of_dvd_right
      refine dvd_trans ?_ (map_dvd (sheet b.I i) P.dvd)
      rw [map_pow, sheet, AlgHom.coe_comp, Function.comp_apply,
        twist_T, map_mul, restrict, res_t, mul_pow]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _
    · simp [P.low.2 k (by omega)]

lemma scalar [Adic.AxTransport] (hb : Boundary b) (h : P.L ≤ N) :
    Sail b P.w N P.y := by
  have e : P.y = fun g => (P.scalarKernel b N).target 1 g () () := by
    funext g
    simp [Kernel.target, Matrix.sum_apply, scalarKernel, P.sum_eq h, y]
  rw [e]
  exact Kernel.sail _ trivial_matching hb continuous_const (by simp) _ _

variable [Fintype d] [DecidableEq d] {F : Frame b d}

def kernel (h : P.Cancels F r n N) : Kernel F (P.w.up r) N where
  M k := P.q k • (T p ^ r * P.θ) • 1 - (spike n k : ℚ_[p]) • P.defect r
  eig k a j := by
    apply Eig.sub
    · simp only [Matrix.smul_apply]
      apply Eig.smul
      by_cases e : a = j
      · simpa [Matrix.one_apply, e] using P.eig.up r
      · simpa [Matrix.one_apply, e] using (Eig.zero (w := P.w.up r) (p := p))
    · exact ((P.eig_defect a j).up r).smul _
  splits i k hk := by
    refine (congrArg (Splits _) ?_).mpr (h.splits i i.isLt k hk)
    rw [mix, mix, smul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [map_sub, map_smul, mapMatrix_smul, map_smul, map_one, sub_mul,
      smul_mul_assoc, smul_mul_assoc, one_mul, smul_mul_assoc, smul_comm,
      mul_smul_comm]
    rfl

lemma kernel_target (h : P.Cancels F r n N)
    (ρ : Gp p →* Matrix d d ℚ_[p]) (g : Gp p) :
    (P.kernel h).target ρ g = P.x ρ r n g := by
  simp only [Kernel.target, kernel, smul_sub, sum_sub_distrib, P.sum_eq h.low, x]
  rw [sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_iff.mpr h.target)) (by
    intro k _ hk
    simp [spike, hk])]
  rw [spike, ite_eq_left rfl, one_smul, y, mul_smul_comm, smul_assoc]

end Template

variable [Fintype d] [DecidableEq d]

public theorem movement [Theta] [TLaws] [Adic.AxTransport]
    {F : Frame b d} {ρ : Gp p →* Matrix d d ℚ_[p]}
    (hm : Matching ρ F) (hb : Boundary b)
    (hc : Continuous ρ) (hi : ∀ g, ‖ρ g‖ ≤ 1) :
    Movement F ρ where
  scalar P _ h := P.scalar hb h
  matrix P _ _ _ h i j := by
    simp_rw [← P.kernel_target h]
    exact Kernel.sail _ hm hb hc hi i j

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
