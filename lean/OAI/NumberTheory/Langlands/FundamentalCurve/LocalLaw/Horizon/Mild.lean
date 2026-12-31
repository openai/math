module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Ember
import OAI.NumberTheory.Langlands.Matrix.Frobenius

/-!
# Subexponential envelope estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology
open scoped Analysis.Langlands.Frobenius

namespace Mild

variable {ι : Type} {d f g : ι → ℝ}

lemma const (p : ∀ i, 0 ≤ d i) (r) : Mild d (fun _ => r) :=
  fun _ h => ⟨|r|,abs_nonneg _,fun i => le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg (p i) h.le))⟩

lemma mono (m : Mild d g) (h : ∀ i, |f i| ≤ g i) : Mild d f := by
  intro t p
  obtain ⟨C,c,r⟩ := m t p
  exact ⟨C,c,fun i => (h i).trans ((le_abs_self _).trans (r i))⟩

lemma norm_mono {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] {f : ∀ i, E i}
    (m : Mild d g) (h : ∀ i, ‖f i‖ ≤ g i) : Mild d (fun i => ‖f i‖) :=
  m.mono fun i => by simpa using h i

lemma abs (m : Mild d f) : Mild d (fun i => |f i|) := by simpa [Mild]

lemma self (p : ∀ i, 0 ≤ d i) : Mild d d := by
  intro t h
  refine ⟨t⁻¹,(inv_pos.mpr h).le,fun i => ?_⟩
  rw [abs_of_nonneg (p i),le_inv_mul_iff₀ h,mul_comm t]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

lemma add (m : Mild d f) (n : Mild d g) : Mild d (fun i => f i + g i) := by
  intro t h
  obtain ⟨C,c,r⟩ := m t h
  obtain ⟨D,k,s⟩ := n t h
  refine ⟨C+D,add_nonneg c k,fun i => ?_⟩
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add (r i) (s i))

lemma mul (m : Mild d f) (n : Mild d g) : Mild d (fun i => f i * g i) := by
  intro t h
  obtain ⟨C,c,r⟩ := m _ (half_pos h)
  obtain ⟨D,k,s⟩ := n _ (half_pos h)
  refine ⟨C*D,mul_nonneg c k,fun i => ?_⟩
  rw [abs_mul,← add_halves t,mul_add,Real.exp_add,mul_mul_mul_comm C]
  exact mul_le_mul (r i) (s i) (abs_nonneg _) (by positivity)

lemma pow (m : Mild d f) (p : ∀ i, 0 ≤ d i) (n : ℕ) : Mild d (fun i => f i ^ n) := by
  induction n with
  | zero => simpa using const p 1
  | succ n ih => simp only [pow_succ]; exact ih.mul m

lemma damp (m : Mild d f)
    (k : ∀ {t : ℝ}, 0 < t → Summable (fun i => Real.exp (-(d i * t))))
    {t : ℝ} (h : 0 < t) :
    Summable (fun i => Real.exp (-(d i * t)) * f i) := by
  obtain ⟨C,_,r⟩ := m _ (half_pos h)
  refine ((k (half_pos h)).mul_left C).of_norm_bounded (fun i => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (r i) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add]; congr 2; ring

end Mild

open scoped _root_.Matrix

open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius in
private lemma prod_trace {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    ‖(A*B).trace‖ ≤ ‖A‖ * ‖B‖ := by
  simpa [Matrix.frobenius_inner_eq_trace,mul_comm,Matrix.frobenius_norm_conjTranspose] using
    norm_inner_le_norm (𝕜:=ℂ) Bᴴ A

variable {G : Type} [Group G] [TopologicalSpace G] (X : UDual G)

lemma trace_mul_bound (A B : X.Mat) :
    ‖(A*B).trace‖ ≤ ‖A‖ * ‖B‖ := prod_trace A B

lemma lit_bound (T M : X.Mat) :
    |litTrace X T M| ≤ X.dim * (‖M‖ * ‖T‖) := by
  rw [litTrace,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (trace_mul_bound ..))
    (Nat.cast_nonneg _)

lemma one_bound : ‖(1:X.Mat)‖ ≤ X.dim := by
  have e : ‖(1:X.Mat)‖^2 = X.dim :=
    (Matrix.frobenius_norm_sq _).trans (by simp [Matrix.one_apply,apply_ite (‖·‖),ite_pow])
  rcases Nat.eq_zero_or_pos X.dim with h|h
  · rw [h] at e ⊢; simp_all
  · have : (1:ℝ) ≤ X.dim := by exact_mod_cast h
    nlinarith

lemma rep_bound (g : G) : ‖X.ρ g‖ ≤ X.dim := by
  rw [← mul_one (X.ρ g)]
  exact (Matrix.frobenius_norm_unitary_mul (X.urep.unitary g) _).trans_le (one_bound X)

lemma norm_flank (g h : G) (M : X.Mat) : ‖X.ρ g * M * X.ρ h‖ = ‖M‖ :=
  (Matrix.frobenius_norm_mul_unitary _ (X.urep.unitary h)).trans
    (Matrix.frobenius_norm_unitary_mul (X.urep.unitary g) _)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
