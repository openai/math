module
public import OAI.NumberTheory.ShaAV.MX.RI.Cramer
public import OAI.NumberTheory.ShaAV.MX.RI.Template

/-!
# Short axis interpolation

Apply the short right inverse lemma to a matrix whose rows are
axis coefficients. Keeping just this univariate slice makes the
cost quadratic, irrespective of dimension.
-/

namespace SAV.MX.RI.Alphabet

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC MvPowerSeries

variable {ι σ : Type} [Fintype ι] {A : Alphabet ι σ} {z : σ} {e q : ℕ} {C : ℝ}

/-- Raw interpolation matrix (just the distinguished axis). -/
@[expose] public def axisMat (A : Alphabet ι σ) (z : σ) (n H : ℕ) :
    Matrix (Fin (H+1)) (Fin n → ι) ℂ :=
  Matrix.of fun i W ↦ coeff (Finsupp.single z i.val) (∏ k, A.y (W k))

private lemma coefficients (h : A.Growth C) (z : σ) (n H : ℕ) :
    Affordable A.K A.S (C * (n+H : ℝ)) (A.axisMat z n H) := by
  intro i W
  refine (h.words n W (Finsupp.single z i.val)).mono ?_
  rw [Finsupp.degree_single]
  apply le_trans (sub_le_self _ (by positivity))
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) h.nonneg
  exact_mod_cast Nat.le_of_lt_succ i.isLt

private lemma to_interp {n H : ℕ} {a : ℝ}
    (h : HasRI (Short A.K A.S a) (A.axisMat z n H))
    (j : ℕ) (hj : j ≤ H) :
    ∃ f, A.Spells n a f ∧ ∀ i : ℕ, i ≤ H →
      coeff (Finsupp.single z i) f = if i = j then 1 else 0 := by
  obtain ⟨D,hD,hs⟩ := h
  let J : Fin (H+1) := ⟨j, by omega⟩
  refine ⟨_,⟨fun W ↦ D W J, fun W ↦ hs W J, rfl⟩, fun i hi ↦ ?_⟩
  let I : Fin (H+1) := ⟨i, by omega⟩
  simp only [map_sum, map_smul, smul_eq_mul]
  calc
    _ = (A.axisMat z n H * D) I J := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun W _ ↦ mul_comm ..
    _ = _ := by simp only [hD, Matrix.one_apply, Fin.ext_iff, I, J]

public lemma Basis.axis (h : A.Basis C) [NumberField A.K] (hS : A.S.Finite)
    (hr : ∀ r, HasRI (· ∈ A.K) (A.axisMat z (r+q) (r*e)))
    (hl : ∀ r p, p ∉ A.S → ∀ v : ℂ ≃+* Cp p,
      HasRI (fun x ↦ x ∈ A.K ∧ (World.fin v).v x ≤ 1) (A.axisMat z (r+q) (r*e))) :
    ∃ L, A.Axis z e q C L := by
  obtain ⟨D,hD,hs⟩ := short_right_inverse A.K hS
  let M := (C + Fintype.card ι + 1) * (q+e+1 : ℝ)
  refine ⟨D * M^2, h, by positivity, fun r ↦ to_interp ?_⟩
  have hc := h.nonneg
  have hlo : (r+q : ℝ) + r*e + 1 ≤ (q+e+1 : ℝ) * (r+1) := by nlinarith
  have hu {x y : ℝ} (hx : x ≤ C + Fintype.card ι + 1) (hy : 0 ≤ y)
      (hy' : y ≤ (r+q : ℝ) + r*e + 1) : x*y ≤ M * (r+1) := by
    unfold M
    rw [mul_assoc]
    exact mul_le_mul hx (hy'.trans hlo) hy (by positivity)
  have hi : (r*e+1 : ℝ) ≤ M * (r+1) := by
    rw [← one_mul (r*e+1 : ℝ)]
    exact hu (by linarith) (by positivity) (by linarith)
  rw [mul_assoc, ← mul_pow]
  apply hs _ (by nlinarith)
  · simpa using hi
  · refine (card_words ι (r+q)).trans (Real.exp_le_exp.mpr ?_)
    rw [Nat.cast_add]
    exact hu (by linarith) (by positivity) (by nlinarith)
  · refine (coefficients h.toGrowth _ _ _).mono ?_
    push_cast
    exact hu (by linarith) (by positivity) (by linarith)
  · obtain ⟨Z,hZ,_⟩ := hr r
    exact ⟨Z,hZ⟩
  · exact hl r

end

end SAV.MX.RI.Alphabet
