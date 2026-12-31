module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ReefDFT.JetMat

/-!
# Low coefficients and the evaluation identity for shortening
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


namespace Surf

open Polynomial Finset

variable {R S : Type} [CommRing R] [CommRing S]

abbrev fan (N L D : ℕ) (z : R) :=
  short N L (lin (1,z)^D)

set_option backward.isDefEq.respectTransparency.types false in
lemma sweep {N L D} (h : N-D = L) (z : R) [Algebra R S] (u v : S) (i : Fin L) :
    (∑ j, fan N L D z i j • (u^(N-j.val-1) * v^j.val)) =
      u^(L-i.val-1) * v^i.val * (v-z • u)^D := by
  have fit := (Homog.linPow (1,z) D).fits h
  trans evalB u v (writeW (win N) (fan N L D z i))
  · simp [writeW, evalB_single, win]
  rw [fan, short, cutM_row, writeW_readW, map_mul, map_pow, evalB_single, win_apply,
    one_smul, evalB_lin]
  · exact congrArg _ (congrArg (· ^ D) (congrArg (· - z • u) (one_smul R v)))
  · refine On.mul (On.single (Set.mem_range_self _)) (q := fun b => (lin (1,z)^D).coeff b ≠ 0)
      (fun _ => id) ?_
    intro a b ha hb
    exact (fit hb _).mpr ha

lemma skim {N L D} (h : N-D = L) (z : R) [Algebra R S] (v : S) (i : Fin L) :
    (∑ j, fan N L D z i j • v^j.val) = v^i.val * (v-algebraMap R S z)^D := by
  simpa [Algebra.algebraMap_eq_smul_one] using sweep h z 1 v i


abbrev center : R[X][X] →+* R := constantCoeff.comp constantCoeff

lemma low (p b : R[X][X]) (h : center b = 0)
    {i j d : ℕ} (k : i+j < d) : ((p * b^d).coeff j).coeff i = 0 := by
  induction d generalizing i j with
  | zero => omega
  | succ d ih =>
    rw [pow_succ, ← mul_assoc, coeff_mul, finsetSum_coeff]
    refine sum_eq_zero ?_
    rintro ⟨u,v⟩ huv
    rw [coeff_mul]
    refine sum_eq_zero ?_
    rintro ⟨x,y⟩ hxy
    have : u+v=j := mem_antidiagonal.mp huv
    have : x+y=i := mem_antidiagonal.mp hxy
    by_cases hv : x+u < d
    · exact mul_eq_zero_of_left (ih hv) _
    obtain rfl : y = 0 := by omega
    obtain rfl : v = 0 := by omega
    exact mul_eq_zero_of_right _ h


def θ (a : R) (n i : ℕ) := a^(n-i) * (n.choose i : R)

lemma map_θ (σ : R →+* S) (a : R) (n i) : σ (θ a n i) = θ (σ a) n i := by simp [θ]

def here (a : R) : R[X] := X+C a

lemma coeff_here_pow (a : R) (n i : ℕ) :
    (here a ^ n).coeff i = θ a n i :=
  coeff_X_add_C_pow ..

lemma here_const (a : R) : constantCoeff (here a) = a := by simp [here]

lemma origin_here (a : R[X]) : center (here a) = constantCoeff a := by
  rw [center, RingHom.comp_apply, here_const]

lemma diagonal (a t : R) (m n i j : ℕ) :
    ((C (here a) ^ m * here (C t) ^ n).coeff j).coeff i =
      θ a m i * θ t n j := by
  rw [← map_pow, coeff_C_mul, coeff_here_pow, ← map_θ, coeff_mul_C, coeff_here_pow]

lemma theta (a : R) (n i : ℕ) :
    (taylor a (X ^ n)).coeff i = θ a n i := by
  rw [taylor_pow, taylor_X]
  exact coeff_here_pow ..

lemma inject {N M} (z : R) (i : Fin N) (j : Fin M) :
    ReefDFT.inject N M z 1 i j = θ z i j := by
  rw [ReefDFT.inject, Matrix.of_apply, one_mul, theta]

end Surf
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
