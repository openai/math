module

public import OAI.NumberTheory.Langlands.Numeric
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Dividing out the aperture factor

A line-growth test for divisibility of the peak polynomials.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium
open MvPolynomial Filter Topology

private theorem ev_diff (p : Bivar) :
    ∃ q : Bivar, ∀ x y, ev p x y - ev p 0 y = x * ev q x y := by
  unfold ev
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp⟩
  | add p p' hp hp' =>
    obtain ⟨q, hq⟩ := hp
    obtain ⟨q', hq'⟩ := hp'
    exact ⟨q + q', fun x y => by rw [map_add,map_add,map_add,mul_add,← hq,← hq']; abel⟩
  | mul_X p i hp =>
    obtain ⟨q, hq⟩ := hp
    cases i
    · exact ⟨p, by simp [mul_comm]⟩
    refine ⟨q * X true, fun x y => ?_⟩
    simp only [map_mul, eval_X, ↓reduceIte]
    rw [← sub_mul, hq, mul_assoc]

/-- Bounds testing near aperture zero, on rational lines
(with optional fixed complex offset `ζ`). -/
def Slow (p : Bivar) (d : ℕ) (c : ℚ) (ζ : ℂ) : Prop :=
  ∀ r : ℚ, ∃ M : ℝ, ∀ a : ℚ, 0 < a → a ≤ 1 →
    ‖ev p a (↑(r + c*a) - ζ)‖ ≤ (a:ℝ)^d * M

variable {d : ℕ} {c : ℚ} {ζ : ℂ} {p : Bivar}

private theorem Slow.zero (h : Slow p (d+1) c ζ) (r : ℚ) :
    ev p 0 (r-ζ) = 0 := by
  obtain ⟨M,hM⟩ := h r
  have l : Continuous (fun a : ℚ => ev p a (↑(r + c*a) - ζ)) := by
    refine p.continuous_eval.comp' (continuous_pi ?_)
    have ca : Continuous (fun a : ℚ => (a:ℂ)) := by
      simpa using (show Continuous (fun a : ℚ => ((a:ℝ):ℂ)) by fun_prop)
    rintro (_|_) <;> simp <;> fun_prop
  have u : Continuous (fun a : ℚ => (a:ℝ)^(d+1) * M) := by fun_prop
  have t : Tendsto id (𝓝[>] (0:ℚ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hh := le_of_tendsto_of_tendsto ((l.norm.tendsto 0).comp t) ((u.tendsto 0).comp t)
    (by filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with a ha; exact hM a ha.1 ha.2)
  simpa using hh

private theorem Slow.once (h : Slow p (d+1) c ζ) :
    X false ∣ p := by
  obtain ⟨q,hq⟩ := ev_diff p
  refine ⟨q, MvPolynomial.funext_set (fun _ => Set.range (fun r : ℚ => (r:ℂ) - ζ))
    (fun _ => Set.infinite_range_of_injective (by intro i j; simp)) (fun x hx => ?_)⟩
  rw [map_mul, eval_X]
  obtain ⟨r,hr⟩ := hx true trivial
  dsimp only at hr
  have e := hq (x false) ((r:ℂ)-ζ)
  rw [h.zero, sub_zero, hr] at e
  unfold ev at e
  rwa [show (fun i : Bool => if i then x true else x false) = x by funext i; cases i <;> rfl] at e

theorem Slow.aperture_dvd (h : Slow p d c ζ) : X false ^ d ∣ p := by
  induction d generalizing p with
  | zero => simp
  | succ d ih =>
    obtain ⟨q,rfl⟩ := h.once
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih (p := q) ?_)
    intro r
    obtain ⟨M,hM⟩ := h r
    refine ⟨M, fun a ha h1 => ?_⟩
    have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
    apply le_of_mul_le_mul_left _ ha'
    simpa [ev, abs_of_pos ha', pow_succ', mul_assoc] using hM a ha h1

/-- Divide out also the constant volume factor, preparing normalized scores. -/
theorem Slow.normalize (h : Slow p d c ζ) {vol : ℝ} (hv : 0 < vol) :
    ∃ q : Bivar, q.totalDegree ≤ p.totalDegree ∧
      ∀ (a : ℚ) (b : ℂ), ev p a b = (vol * (a:ℝ)^d) • ev q a b := by
  by_cases z : p = 0
  · exact ⟨p, le_rfl, by simp [z,ev]⟩
  obtain ⟨q,rfl⟩ := h.aperture_dvd
  refine ⟨C ((vol:ℂ)⁻¹) * q, (totalDegree_mul ..).trans ?_, fun a b => ?_⟩
  · rw [totalDegree_C, zero_add]
    exact totalDegree_le_of_dvd_of_isDomain (dvd_mul_left ..) z
  · simp [ev, Complex.real_smul]
    have : (vol:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    field_simp

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium
