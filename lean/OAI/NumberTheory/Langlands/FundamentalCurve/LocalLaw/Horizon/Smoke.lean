module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Mild
import OAI.NumberTheory.Langlands.UDual.CasimirCount
import OAI.NumberTheory.Langlands.UDual.CasimirBasic
import OAI.NumberTheory.Langlands.Matrix.Frobenius
import OAI.NumberTheory.Langlands.UDual.Schur

/-!
# Exponential damping by Casimir counting
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology Module
open scoped Analysis.Langlands.Frobenius

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]

private lemma diff_bound (X : UDual G) (y : LieAlg G) :
    ‖X.diff y‖ ≤ X.dim * (‖y‖ * Real.sqrt X.casimir) := by
  let C := ‖y‖ * Real.sqrt X.casimir
  have h i j : ‖X.diff y i j‖ ≤ C := by
    let v : X.Space := PiLp.single 2 j 1
    have k := (PiLp.norm_apply_le _ i).trans (X.norm_diffAct_le y v)
    change ‖(X.diff y).mulVec v.ofLp i‖ ≤ _ at k
    simpa [v] using k
  refine le_of_sq_le_sq ?_ (by positivity)
  refine (Matrix.frobenius_norm_sq (X.diff y)).trans_le ?_
  exact (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h i j) 2))).trans_eq (by simp [C]; ring)

private lemma geom {t : ℝ} (p : 0 < t) :
    Summable (fun n : ℕ => Real.exp (-(n*t))) := by
  simp_rw [← mul_neg,Real.exp_nat_mul]
  exact summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos p))

private lemma shell_sum {ι : Type} {d : ι → ℝ} (p : ∀ i, 0 ≤ d i)
    {C : ℕ → ℝ} (m : Mild (fun n : ℕ => (n:ℝ)) C)
    (k : ∀ (n : ℕ) (s : Finset ι), (∀ i ∈ s, d i ≤ n+1) → s.card ≤ C n)
    {t : ℝ} (h : 0 < t) : Summable (fun i => Real.exp (-(d i * t))) := by
  let r i := ⌊d i⌋₊
  refine summable_of_sum_le (c:=∑' n : ℕ, Real.exp (-(n*t)) * C n)
    (fun i => (Real.exp_pos _).le) (fun s => ?_)
  rw [← Finset.sum_fiberwise_of_maps_to (t:=s.image r)
    (fun i hi => Finset.mem_image_of_mem r hi)]
  have nn n : 0 ≤ C n := by simpa using k n ∅ (by simp)
  refine LE.le.trans ?_ ((m.damp geom h).sum_le_tsum (s.image r)
    (fun i _ => mul_nonneg (Real.exp_pos _).le (nn i)))
  refine Finset.sum_le_sum (fun n _ => ?_)
  let u := s.filter (fun i => r i = n)
  have l : (u.card : ℝ) ≤ C n :=
    k n u (fun i hi => by
      rw [← (Finset.mem_filter.mp hi).2]; exact (Nat.lt_floor_add_one _).le)
  calc
    _ ≤ ∑ _ ∈ u, Real.exp (-(n*t)) := Finset.sum_le_sum (fun i hi => by
      rw [← (Finset.mem_filter.mp hi).2]
      exact Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_right (Nat.floor_le (p i)) h.le)))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left l (Real.exp_pos _).le

public theorem smoke {d : UDual G → ℝ} (p : ∀ X, 0 ≤ d X)
    (s : ∃ c : ℝ, 0 < c ∧ ∀ X, d X * (d X+1) = c * X.casimir) :
    Smoke d := by
  obtain ⟨c,h,e⟩ := s
  obtain ⟨C,_,k⟩ := UDual.casimir_count G
  let A (x : ℝ) := 1 + c⁻¹ * (x+1) * (x+1+1)
  let K (x : ℝ) := C * A x ^ finrank ℝ (LieAlg G)
  have lo {x} (n : 0 ≤ x) : 1 ≤ A x := le_add_of_nonneg_right (by positivity)
  have bound {x} (n : 0 ≤ x) (X) (l : d X ≤ x+1) : X.casimir ≤ A x ^ 2 := by
    refine LE.le.trans ?_ (le_self_pow₀ (lo n) (by decide))
    unfold A
    rw [mul_assoc]
    refine LE.le.trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [le_inv_mul_iff₀ h, ← e]
    exact mul_le_mul l (by gcongr) (by have := p X; positivity) (by positivity)
  have count {x} (n : 0 ≤ x) (s : Finset _) (l : ∀ X ∈ s, d X ≤ x+1) :
      (∑ X ∈ s, (X.dim : ℝ)^2) ≤ K x :=
    k (A x) (lo n) s (fun X m => bound n X (l X m))
  have a {ι : Type} {r : ι → ℝ} (n : ∀ i, 0 ≤ r i) : Mild r (fun i => A (r i)) := by
    have u := Mild.const n 1
    have v := (Mild.self n).add u
    exact u.add (((Mild.const n _).mul v).mul (v.add u))
  have m {ι : Type} {r : ι → ℝ} (n : ∀ i, 0 ≤ r i) : Mild r (fun i => K (r i)) :=
    (Mild.const n _).mul ((a n).pow n _)
  have b (X : UDual G) : (1 : ℝ) ≤ X.dim := by exact_mod_cast X.dim_pos
  have dim : Mild d (fun X => X.dim) := by
    refine (m p).mono (fun X => ?_)
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    refine (le_self_pow₀ (b X) (show 2 ≠ 0 by decide)).trans ?_
    simpa using count (p X) {X} (by simp)
  refine ⟨p,dim,fun y => ?_,shell_sum p (m (fun _ => Nat.cast_nonneg _)) ?_⟩
  · have q : Mild d (fun X => Real.sqrt X.casimir) := by
      refine (a p).mono (fun X => ?_)
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_iff.mpr ⟨zero_le_one.trans (lo (p X)),bound (p X) X (by simp)⟩
    exact (dim.mul ((Mild.const p ‖y‖).mul q)).norm_mono (fun X => diff_bound X y)
  · intro n s l
    refine LE.le.trans ?_ (count (Nat.cast_nonneg n) s l)
    simpa using Finset.sum_le_sum (s:=s) (fun X _ => one_le_pow₀ (n:=2) (b X))

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
