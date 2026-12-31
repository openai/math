module

public import OAI.NumberTheory.Langlands.DyadicKMAPI
public import OAI.NumberTheory.Langlands.LMS.DichotomyAPI
public import OAI.Probability.Langlands.ProbabilityDefs
import Mathlib.MeasureTheory.Function.L2Space
import OAI.Geometry.Langlands.RelativeDisplacement
import Mathlib.Tactic.LinearCombination

/-!
# How to prove that a MomentExpr is a continuous affine cost

`ContinuousMoments` is an auxiliary analytic fact used for convergence
of expectations, isolated here for modularity. For probability measures
it suffices to have convergence of calls, means and second moments
(or fixed compact support).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.KM

open Geometry.Langlands Probability.Langlands
open _root_.MeasureTheory Filter Topology

universe u v

def Growth (f : ℝ → ℝ) : Prop := ∃ c : ℝ, ∀ x, |f x| ≤ c * (1 + x ^ 2)

def ContinuousMoments : Prop :=
  ∀ {ι : Type u} (l : Filter ι) (M : ι → Measure ℝ) (m : Measure ℝ),
    (∀ i, IsProbabilityMeasure (M i)) → IsProbabilityMeasure m →
    (∀ i, MemLp id 2 (M i)) → MemLp id 2 m →
    (∀ s, Tendsto (fun i => callPayoff (M i) s) l (𝓝 (callPayoff m s))) →
    Tendsto (fun i => ∫ x, x ∂(M i)) l (𝓝 (∫ x, x ∂m)) →
    (Tendsto (fun i => ∫ x, x ^ 2 ∂(M i)) l (𝓝 (∫ x, x ^ 2 ∂m)) ∨
      ∃ r, (∀ i, ∀ᵐ x ∂(M i), |x| ≤ r) ∧ (∀ᵐ x ∂m, |x| ≤ r)) →
    ∀ f, Continuous f → Growth f →
      Tendsto (fun i => ∫ x, f x ∂(M i)) l (𝓝 (∫ x, f x ∂m))


theorem growth_integrable {m : Measure ℝ} [IsFiniteMeasure m] (hm : MemLp id 2 m)
    {f : ℝ → ℝ} (hf : Continuous f) (hg : Growth f) :
    Integrable f m := by
  obtain ⟨c, hc⟩ := hg
  have h : Integrable (fun x => c * (1 + x ^ 2)) m :=
    ((integrable_const (1 : ℝ)).add hm.integrable_sq).const_mul _
  exact h.mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hc x))

variable {F : (ℕ → Measure ℝ) → ℝ}

theorem moment_tendsto (hF : MomentExpr F) {ι : Type*} (l : Filter ι)
    (M : ι → ℕ → Measure ℝ) (m : ℕ → Measure ℝ)
    (h : ∀ k f, Continuous f → Growth f →
      Tendsto (fun i => ∫ x, f x ∂(M i k)) l (𝓝 (∫ x, f x ∂(m k)))) :
    Tendsto (fun i => F (M i)) l (𝓝 (F m)) := by
  induction hF with
  | integral k f hf hg => exact h k f hf hg
  | const a => exact tendsto_const_nhds
  | add _ _ i j => exact i.add j
  | sub _ _ i j => exact i.sub j
  | mul a _ i => exact i.const_mul _

variable {C : Ac.{u}} [Tensor C] [Rows C] {b : Bool} {A : Row C}

theorem prob (S : LMS C b) (x y : S A) :
    IsProbabilityMeasure (displacement x y) := by
  rw [isProbabilityMeasure_iff_real, displacement_univ, S.mass]

theorem map_dyadic {S : LMS C b} {T : LMS C} (f : S.Hom T) (x : S A) (k : ℕ) :
    f (S.dyadic x k) = T.dyadic (f x) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change f (S.mul (S.dyadic x k) _) = T.mul (T.dyadic _ k) _
    rw [f.map_mul, ih]

theorem moment_split (hF : MomentExpr F) {S : LMS C} (s : HalfSplit S) (x y : S A) :
    F (S.dyadicDisp x y) =
      (F (s.left.dyadicDisp (s.f x) (s.f y)) + F (s.right.dyadicDisp (s.g x) (s.g y))) / 2 := by
  induction hF with
  | integral k f hf hg =>
    have h := s.displacement_eq (S.dyadic x k) (S.dyadic y k)
    rw [map_dyadic, map_dyadic, map_dyadic, map_dyadic] at h
    simp only [dyadicDisp]
    rw [h, integral_smul_measure, integral_add_measure
      (growth_integrable (memLp_displacement ..) hf hg)
      (growth_integrable (memLp_displacement ..) hf hg),
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  | const a =>
    change a = (a + a) / 2
    ring
  | add _ _ i j => linear_combination i + j
  | sub _ _ i j => linear_combination i - j
  | mul a _ i => linear_combination a * i

end OAI.NumberTheory.Langlands.LMS.KM
