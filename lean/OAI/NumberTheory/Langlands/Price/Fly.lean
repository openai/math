module

public import OAI.NumberTheory.Langlands.Price.Flight
import OAI.NumberTheory.Langlands.Price.CompareBasic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Straight-line comparison
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Price

open Set
open scoped Real

variable {C : TriCat.{0}} {P : ℂ → Price C} {z w : ℂ} {K : ℝ}

private structure Forward (p q : Price C) (d : ℝ) : Prop where
  mass (X) : q.mass X ≤ Real.exp d * p.mass X
  loss : p.UpperLoss q d
  error : p.Error q.Z (Real.exp d - 1)

private lemma Flight.forward {u u' : ℝ → ℂ} (h : Flight P 0 1 u u') (k : 0 ≤ K)
    (s : ∀ t ∈ Icc 0 1, ∀ v ∈ velocities P (u t), ‖u' t * v‖ ≤ K) :
    Forward (P (u 0)) (P (u 1)) K := by
  have d t : HasDerivAt (fun t => K*t) K t := by
    simpa using (hasDerivAt_id' t).const_mul K
  have m t (i : t ∈ Icc 0 1) X :
      (P (u t)).mass X ≤ Real.exp (K*t) * (P (u 0)).mass X := by
    simpa using (h.mono le_rfl i.1 i.2).mass_upper (fun t _ => d t)
      (fun r j v w => (Complex.re_le_norm _).trans (s _ ⟨j.1,j.2.trans i.2⟩ _ w)) X
  have e : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr h.le
  refine ⟨fun X => by simpa using m _ e X, ?_, ?_⟩
  · refine (h.phase (fun t _ => d t) continuousOn_const
      (fun r j v w => (Complex.im_le_norm _).trans (s r j v w))).mono ?_
    simpa using div_le_self k (show 1 ≤ π by linarith [Real.two_le_pi])
  intro X
  have z t (i : t ∈ Icc 0 1) :
      HasDerivAt (fun t => (P (u t)).Z X - (P (u 0)).Z X)
        (u' t * jet P (u t) X) t :=
    (((h.germ _ i).hasDeriv X).scomp t (h.der _ i)).sub_const _

  rw [← mul_one K]
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t i => (z t i).continuousAt.continuousWithinAt)
    (fun t i => (z t (Ico_subset_Icc_self i)).hasDerivWithinAt)
    (by simp) (fun t => (((d t).exp).sub_const 1).mul_const ((P (u 0)).mass X)) ?_ e
  intro t j
  have i := Ico_subset_Icc_self j
  calc
    _ ≤ K * (P (u t)).mass X := by
      simpa using ((h.germ _ i).disk (a := 0) (b := u' t)).mpr (by simpa using s t i) X
    _ ≤ _ := by rw [mul_comm _ K,mul_assoc]; gcongr; exact m _ i _

public lemma flight_line (f : ∀ x ∈ segment ℝ z w, Germ P x) :
    Flight P 0 1 (AffineMap.lineMap z w) (fun _ => w-z) :=
  ⟨zero_le_one, fun _ i => f _ (lineMap_mem_segment _ _ _ i),
    fun _ _ => AffineMap.hasDerivAt_lineMap,continuousOn_const⟩

public lemma close_line (f : ∀ x ∈ segment ℝ z w, Germ P x) (k : 0 ≤ K)
    (s : ∀ x ∈ segment ℝ z w, ∀ v ∈ velocities P x, ‖v‖ ≤ K) :
    (P z).Close (P w) (K * ‖w-z‖) := by
  have u (a b : ℂ) (e : segment ℝ a b = segment ℝ z w) (l : ‖b-a‖ = ‖w-z‖) :
      Forward (P a) (P b) (K * ‖w-z‖) := by
    rw [← e] at f s
    have h := flight_line f
    simpa using h.forward (mul_nonneg k (norm_nonneg (w-z))) (fun t i v m => by
      rw [norm_mul,l,mul_comm]
      gcongr
      exact s _ (lineMap_mem_segment _ _ _ i) v m)
  have h := u z w rfl rfl
  have g := u w z (segment_symm ..) (norm_sub_rev ..)
  exact ⟨by positivity,disp_of_low (@h.loss) (@g.loss),h.mass,h.error,g.mass,g.error⟩

end OAI.NumberTheory.Langlands.Price
