module

public import OAI.NumberTheory.Langlands.GM.Diff.Velocity
public import OAI.NumberTheory.Langlands.GM.Gauge
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Gauge for conjugation actions
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

open NormedSpace
open scoped _root_.Matrix Matrix.Norms.Operator

variable {J : Type} [Fintype J] [DecidableEq J]

private theorem dir (X : M J ℂ) :
    HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
  have f : HasFDerivAt exp (1 : M J ℂ →L[ℝ] M J ℂ) ((0 : ℝ) • X) := by
    rw [zero_smul]
    exact hasFDerivAt_exp_zero
  simpa using! f.comp_hasDerivAt 0 ((hasDerivAt_id' (0 : ℝ)).smul_const X)

theorem comm_of_exp {Y X : M J ℂ} (h : ∀ t : ℝ, Commute (exp (t • X)) Y) :
    Commute X Y := by
  apply ((dir X).mul_const Y).unique
  convert! (dir X).const_mul Y using 1
  exact funext fun t => (h t).eq

private theorem dir_ad (X Y : M J ℂ) :
    HasDerivAt (fun t : ℝ => adG (uexp (t • X)) Y) (X*Y - Y*X) 0 := by
  simpa [adG_apply,← uexp_neg,sub_eq_add_neg] using!
    ((dir X).mul_const Y).mul (dir (-X))

variable {ι : Type} [Finite ι]

/-- Gauge using conjugations parameterized by the matrix subspace U. -/
theorem gauge_ad (U : Submodule ℝ (M J ℂ)) (s : Set (ι → M J ℂ)) (hs : s.Nonempty)
    (stay : ∀ x ∈ s, ∀ Y ∈ U, (fun i => adG (uexp Y) (x i)) ∈ s)
    (tan : ∀ x ∈ s, ∀ d : Diff, ∃ Y ∈ U, ∀ i, d.mat (x i) = Y * x i - x i * Y) :
    ∃ x ∈ s, ∀ i j k, IsAlgebraic ℚ (x i j k) := by
  let := Fintype.ofFinite ι
  let f (t : ι × J × J) : (ι → M J ℂ) →L[ℝ] ℂ :=
    (Matrix.entryLinearMap ℝ ℂ t.2.1 t.2.2).toContinuousLinearMap.comp (.proj t.1)
  let act (x : ι → M J ℂ) (e : U) i := adG (uexp e.val) (x i)
  have ha : ContDiff ℝ 1 (Function.uncurry act) := by
    have hh : ContDiff ℝ 1 (exp : M J ℂ → M J ℂ) :=
      contDiff_iff_contDiffAt.mpr fun _ => (exp_analytic _).contDiffAt
    have hi : ContDiff ℝ 1 (fun p : (ι → M J ℂ) × U => p.2.val) :=
      U.subtypeL.contDiff.comp contDiff_snd
    refine contDiff_pi.mpr fun i => ?_
    simp only [Function.uncurry,act,adG_apply,← uexp_neg,val_uexp]
    exact ((hh.comp hi).mul (contDiff_pi.mp contDiff_fst i)).mul (hh.comp hi.neg)
  have hz (x) : act x 0 = x := funext fun i => by simp [act,adG_apply]
  obtain ⟨x,hx,h⟩ := gauge_complex s hs act ha hz (fun x hx e => stay x hx _ e.2) f (by
    intro x hx d
    obtain ⟨Y,hY,h⟩ := tan x hx d
    refine ⟨⟨Y,hY⟩,fun i => d.mat (x i),hasDerivAt_pi.mpr (fun i => ?_),fun _ => rfl⟩
    rw [h i]
    exact dir_ad Y (x i))
  exact ⟨x,hx,fun i j k => h (i,j,k)⟩

theorem gauge_single (U : Submodule ℝ (M J ℂ)) (s : Set (M J ℂ)) (hs : s.Nonempty)
    (stay : ∀ x ∈ s, ∀ Y ∈ U, adG (uexp Y) x ∈ s)
    (tan : ∀ x ∈ s, ∀ d : Diff, ∃ Y ∈ U, d.mat x = Y * x - x * Y) :
    ∃ x ∈ s, ∀ i j, IsAlgebraic ℚ (x i j) := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy,h⟩ := gauge_ad U { f : Unit → M J ℂ | f () ∈ s }
    ⟨fun _ => x,hx⟩ (fun _ h => stay _ h) (fun f hf d => by
      obtain ⟨Y,hY,h⟩ := tan _ hf d
      exact ⟨Y,hY,fun | () => h⟩)
  exact ⟨y (),hy,h ()⟩

end OAI.NumberTheory.Langlands.GM
