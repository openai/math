module

public import OAI.NumberTheory.RankCircuits.Window.Lap.Cut

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


namespace Lap

variable (S : Set Nat.Primes)

/-- Full score kernel. `z` is storage-squared, `c` rank correction,
`J` average mixed kernel, `i` like-mark sign ±1. -/
def profile (X z c : ℝ) (J : ℝ → ℝ) (i : ℝ) (d : ℝ) : ℝ :=
  (z * Z S d + (c-X⁻¹)) + i * J d

lemma cont_profile {J : ℝ → ℝ} (h : Continuous J) (X z c i : ℝ) :
    Continuous (profile S X z c J i) :=
  (((continuous_Z _).const_mul _).add_const _).add (h.const_mul _)

variable {S}

lemma scalar_score (hf : KernelFacts S) (n : ℕ) (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X in atTop, ∀ {U D z : ℝ} {J : ℝ → ℝ}, X^(n+2) ≤ U → |D| ≤ X^n → |z| ≤ X^n →
      Continuous J → ∀ i, c + i * score (X^(n+1)) U 0 J ≤
        score (X^(n+1)) U D (profile S X z c J i) + 6*ε := by
  obtain ⟨C,p,hC,hZ⟩ := hf.poly_Z
  obtain ⟨M,hM,hl⟩ := hf.lap_Z
  have htend : Tendsto (fun X : ℝ => (X^(n+1))⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_pow_atTop (by omega))
  filter_upwards [htend.eventually hl, eventually_ge_atTop 1,
    eventually_ge_atTop ε⁻¹, eventually_ge_atTop (M/ε),
    cut_approx n p (A := 2+|c|) (by positivity) hC.le he] with X hl hX hi hM' ha
  intro U D z J hU hD hz hJ i
  let t := X^(n+1)
  have hx := zero_lt_one.trans_le hX
  have ht : 0 < t := by unfold t; positivity
  have := prob ht
  let g (d : ℝ) := z * Z S d + (c-X⁻¹)
  have hg : Continuous g := ((continuous_Z _).const_mul _).add_const _
  have hb (x : ℝ) (h : 0 ≤ x) :
      |cut U D g x - g x| ≤ X^n * (2 + |c| + C*(1+x)^p) := by
    unfold cut
    split
    · rw [sub_self, abs_zero]; positivity
    have hb₀ : |c-X⁻¹| ≤ X^n * (|c|+1) :=
      (abs_sub ..).trans ((add_le_add le_rfl (by
        rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ hX)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hX)))
    unfold g
    apply (abs_sub ..).trans
    rw [abs_neg]
    calc
      _ ≤ X^n + (X^n * (C*(1+x)^p) + X^n * (|c|+1)) :=
        add_le_add hD ((abs_add_le ..).trans (add_le_add
          (by rw [abs_mul]; gcongr; exact hZ x h) hb₀))
      _ = _ := by ring
  obtain ⟨gi,herr⟩ := ha hg hg hb (by
    rintro x ⟨h,h'⟩
    rw [cut, ite_eq_left (And.intro h (h'.trans hU)), sub_self, abs_zero]
    exact he.le)
  have zi : Integrable (fun d => z * Z S d) (expo t) := by
    simpa [g, Pi.sub_def] using gi.sub (integrable_const (c-X⁻¹))
  change |score t U D g - (∫ d, z * Z S d + (c-X⁻¹) ∂expo t)| ≤ 4*ε at herr
  rw [integral_add zi (integrable_const _), integral_const, probReal_univ,
    one_smul, integral_const_mul, int_expo ht] at herr
  have herr' : |z * (t⁻¹ * lap (Z S) t⁻¹)| ≤ ε := calc
    _ ≤ X^n * (t⁻¹*M) := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr ht)]
      apply mul_le_mul hz (mul_le_mul_of_nonneg_left hl (by positivity))
        (by positivity) (by positivity)
    _ = M/X := by unfold t; rw [pow_succ]; field_simp
    _ ≤ ε := (div_le_iff₀ hx).mpr (by rw [mul_comm]; exact (div_le_iff₀ he).mp hM')
  have eq : score t U D (profile S X z c J i) = score t U D g + i * score t U 0 J := by
    rw [score, score, score, ← integral_const_mul, ← integral_add
      (intable_cut hg (expo t)) ((intable_cut hJ (expo t)).const_mul _)]
    congr 1
    ext d
    unfold cut
    split
    · rfl
    · simp
  rw [eq]
  have hi' : X⁻¹ ≤ ε := by simpa using one_div_le_one_div_of_le (inv_pos.mpr he) hi
  linarith only [hi', abs_le.mp herr, abs_le.mp herr']

end Lap

end OAI.NumberTheory.RankCircuits.Window
