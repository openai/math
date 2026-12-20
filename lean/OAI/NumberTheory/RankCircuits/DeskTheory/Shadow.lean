module

public import OAI.NumberTheory.RankCircuits.W.Tag
import OAI.Algebra.Order.MultiplicationBounds
import OAI.LinearAlgebra.TensorProduct.Induction

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open NumberField Filter Spectrum
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Scene} {α β : Type}
variable {p : Nat.Primes}

namespace Shadow

open Real WPrism

variable {v : FinEmb K p} {J : ℤ} (P : WPrism v J)
variable {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]

omit [NumberField K] in
lemma eval_le_one (v : FinEmb K p) (j : ℤ) (x : Over K (W p A)) :
    ‖W.branchEval v j x‖ ≤ 1 := by
  induction x using TensorProduct.inductionWithZero with
  | zero => simp
  | tmul x y =>
    rw [W.branchEval_tmul, Algebra.algebraMap_eq_smul_one]
    exact (norm_mul_le ..).trans (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (W.norm_ghost_le _ _) (norm_nonneg _)
      ((norm_smul_le ..).trans (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (finEmb_norm_le_one _ _) (norm_nonneg _)
        WBase.one_le)))
  | add x y hx hy =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)

lemma beta_norm {i k : Node K J} (ne : i ≠ k) :
    ‖P.eval i (P.β k)‖ ≤ exp (-(P.c i k * ((p.val:ℝ)^i.1.val * P.μ))) := by
  obtain ⟨a,-,h⟩ := P.c_eq ne
  rw [P.beta_dvd,map_sub,sub_eq_zero,map_mul,map_pow] at h
  rw [h,norm_mul,norm_pow,PrismRaw.U,P.eval_ofL,P.eval_ofL,P.ζ_u,← exp_nat_mul,mul_neg]
  exact mul_le_of_le_one_right (exp_pos _).le (W.norm_ghost_le _ _)

variable [IsGalois ℚ K]

lemma branch_norm {i k : Node K J} (ne : i ≠ k) {m : ℕ} {x : Over K (W p A)}
    (hx : x ∈ W.branch (color v k) k.1.val ^ m) :
    ‖W.branchEval (color v i) i.1.val x‖ ≤
      exp (-(m * (P.c i k * ((p.val:ℝ)^i.1.val * P.μ)))) := by
  obtain ⟨y,rfl⟩ := (P.mem_branch_pow k m x).mp hx
  rw [map_mul, map_pow, P.color_eval, ← map_pow, ← Algebra.smul_def, ← mul_neg,
    exp_nat_mul]
  apply (norm_smul_le ..).trans
  rw [norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (eval_le_one _ _ _)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (beta_norm P ne) m)

/-- Shift valuation. At j=0 we also use this positive bound (in that case m>0 implies exact zero). -/
def toll (p : Nat.Primes) (j : ℤ) := (p.val:ℝ)^(-max j 0) * log p.val

lemma toll_pos (p : Nat.Primes) (j : ℤ) : 0 < toll p j :=
  mul_pos (zpow_pos (by exact_mod_cast p.property.pos) _)
    (log_pos (by exact_mod_cast p.property.one_lt))

omit [IsGalois ℚ K] in
lemma c_toll (u : Unram K p) (i k : Shift J) (hi : i.val = 0) (hk : k.val ≠ 0)
    (σ : Gal(K/ℚ)) :
    (P.c (i,σ) (k,frobeniusAt v ^ k.val * σ):ℝ) * P.μ = toll p k.val := by
  rcases hk.lt_or_gt with h|h
  · let m := (-k.val).toNat
    have em : (m:ℤ) = -k.val := by omega
    have g := P.c_unram_lt u (j := k) (j' := i) (by exact h.trans_eq hi.symm) m (by omega)
      (frobeniusAt v ^ k.val * σ)
    rw [show frobeniusAt v ^ m * (frobeniusAt v ^ k.val * σ) = σ by
          rw [← mul_assoc, ← zpow_natCast, em,zpow_neg,inv_mul_cancel,one_mul]] at g
    rw [P.c_symm, g,P.e_mul,toll,max_eq_right h.le,hi]
  · have e : (k.val.toNat:ℤ) = k.val := by omega
    have g := P.c_unram_lt u (j := i) (j' := k) (by exact hi.trans_lt h)
      k.val.toNat (by omega) σ
    rw [← zpow_natCast,e] at g
    rw [g,P.e_mul,toll,max_eq_left h.le]

variable [PrismAPI]

lemma norm_shift (u : Unram K p) (j : ℤ) (σ : Gal(K/ℚ)) (m : ℕ) (x : Over K (W p A))
    (hx : x ∈ W.branch (PrismRaw.changeColor v (frobeniusAt v ^ j * σ)) j ^ m) :
    ‖W.branchEval (PrismRaw.changeColor v σ) 0 x‖ ≤ exp (-(m * toll p j)) := by
  by_cases hj : j = 0
  · subst j
    rw [zpow_zero,one_mul] at hx
    by_cases hm : m = 0
    · simpa [hm] using eval_le_one (PrismRaw.changeColor v σ) 0 x
    · rw [(W.mem_branch ..).mp (Ideal.pow_le_self hm hx),norm_zero]
      exact (exp_pos _).le
  obtain ⟨P,_⟩ := PrismAPI.fine v (max j 0) 1 zero_lt_one
  let y : Shift (max j 0) := ⟨0,le_max_right _ _⟩
  let z : Shift (max j 0) := ⟨j,le_max_left _ _⟩
  have h := branch_norm P (i := (y,σ)) (k := (z,frobeniusAt v ^ j * σ))
    (fun e => hj (congrArg (fun t => t.1.val) e.symm)) hx
  rw [show y.val = 0 by rfl,zpow_zero,one_mul, c_toll P u y z rfl hj σ] at h
  exact h

open scoped Pointwise in
/-- For unramified p, a tag at momentum shifted by p^j
gives an A-world valuation lower bound for the Frobenius-adjusted payload here. -/
lemma norm_tag (u : Unram K p) (w : World S p α)
    (F : Frame S) {U : Set F.M} (hU : IsCell U) (j : ℤ) (σ : Gal(K/ℚ))
    (m : ℕ) (f : α → 𝓞 K)
    (tag : w.Tag F (((p.val:ℝ)^j) • U)
      (PrismRaw.changeColor v (frobeniusAt v ^ j * σ)) m f) :
    ‖w.M.act.e F U (w.x.val (fun i => v (σ (f i))))‖ ≤ exp (-(m * toll p j)) := by
  have h := norm_shift (v := v) u j σ m _ ((w.tag_iff_shift F hU _ m j f).mp tag)
  rw [w.M.branchEval_oe _ _ hU,w.branchEval_signal] at h
  exact h

end Shadow

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
