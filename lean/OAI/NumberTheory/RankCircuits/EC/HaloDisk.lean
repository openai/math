module
public import OAI.NumberTheory.RankCircuits.EC.Halo
public import OAI.NumberTheory.RankCircuits.EC.DiskMax
public import Mathlib.Algebra.Group.ForwardDiff

/-!
# Halo as a function of the label

Elliptic regular. On the zero disk with safe shift,
the mth forward difference is bounded by the mth power of
the distance of the step.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open fwdDiff

variable {n : ℕ}

lemma Theta.halo_ell (T : Theta) (x : Grid n) (b : Pt) :
    T.Ell {y | n • y + b ≠ 0} (T.halo x b) := by
  obtain ⟨b,rfl⟩ := pr_surjective b
  refine Theta.ell_of_sections (T.ray_sec x.up_mem b)
    (((T.sec_psi b).pull_nat n).adjust (by simp) rfl) ?_
  intro y h
  have ne : T.psi b (n • y) ≠ 0 := by simpa using h
  exact ⟨ne,(div_eq_iff ne).mp (T.halo_ray x.pr_up b y).symm⟩

lemma Model.rho_zsmul_le (E : Model) (w : World) [Mist.Ultra w.v]
    (n : ℤ) (P) : E.rho w (n • P) ≤ E.rho w P := by
  rcases n with n | n
  · exact E.rho_nsmul_le ..
  · rw [negSucc_zsmul, E.rho_neg]; exact E.rho_nsmul_le ..

namespace Geo

variable (E : Geo) (w : World)

lemma halo_v (x : Grid n) (b y : Pt) :
    w.v (E.T.halo x b y) =
      (E.delta w (x.val + (n • y + b)) / E.delta w (x.val + b)) /
      (E.delta w (n • y + b) / E.delta w b) := by
  have a := map_add ((E.quad w).diff x.val) (n • y) b
  have e : (E.quad w).diff x.val (n • y) = 0 := by
    rw [map_nsmul,Quadratic.symm,←map_nsmul,x.val_killed,map_zero]
  rw [e,zero_add,Quadratic.diff_apply,Quadratic.diff_apply] at a
  unfold Theta.halo Theta.beam
  rw [map_div₀,map_div₀,map_div₀,v_psi,v_psi,metric,metric,map_add,map_nsmul,
    x.pr_up,pr_up,pr_up]
  rw [mul_div_mul_comm,mul_div_mul_comm (E.delta w (n • y + b)),
    mul_div_mul_comm,← Real.exp_sub,← Real.exp_sub,← Real.exp_sub]
  convert mul_one _ using 2
  rw [Real.exp_eq_one_iff]
  linarith only [a]

variable [Mist.Ultra w.v] (good : E.slack w = 1)

include good

lemma halo_v_disk (x : Grid n) {b y} (hb : E.rho w b = 1)
    (hx : E.rho w (x.val + b) = 1) (hy : E.rho w y < 1) :
    w.v (E.T.halo x b y) = 1 := by
  rw [halo_v, add_left_comm _ (n • y)]
  mist only [good,hb,hx,hy]

lemma ell_difference {y} (hy : E.rho w y < 1) (d : ℕ) (i : ℤ) {f : Pt → ℂ} {B : ℝ}
    (h : E.T.Ell {z | E.rho w z < 1} f)
    (b : ∀ z, E.rho w z < 1 → w.v (f z) ≤ B) :
    w.v (Δ_[1]^[d] (fun j ↦ f (j • y)) i) ≤ B * E.rho w y ^ d := by
  induction d generalizing f B with
  | zero =>
    rw [Function.iterate_zero_apply,pow_zero,mul_one]
    exact b _ ((E.rho_zsmul_le ..).trans_lt hy)
  | succ d ih =>
    have add z (hz : E.rho w z < 1) : E.rho w (z+y) < 1 := by mist only [hy,hz]
    let g z := f (z+y) - f z
    rw [Function.iterate_succ_apply,
      show Δ_[1] (fun j : ℤ ↦ f (j • y)) = fun j ↦ g (j • y) by
        ext; rw [fwdDiff,add_smul,one_smul],
      pow_succ', ←mul_assoc]
    refine ih ((h.translate y add).sub h) ?_
    intro z hz
    simpa using E.ell_lipschitz w good zero_lt_one le_rfl h b (add z hz) hz

lemma halo_difference (x : Grid n) {b y} (hb : E.rho w b = 1)
    (hx : E.rho w (x.val + b) = 1) (hy : E.rho w y < 1) (d : ℕ) (i : ℤ) :
    w.v (Δ_[1]^[d] (fun j ↦ E.T.halo x b (j • y)) i) ≤ E.rho w y ^ d := by
  rw [← one_mul (_ ^ d)]
  refine E.ell_difference w good hy d i ((E.T.halo_ell x b).restrict ?_)
    (fun z hz ↦ (E.halo_v_disk w good x hb hx hz).le)
  intro z hz
  change E.rho w z < 1 at hz
  change n • z + b ≠ 0
  have e : E.rho w (n • z + b) = 1 := by mist only [hb,hz]
  mist only [e]

end Geo
end OAI.NumberTheory.RankCircuits.EC
