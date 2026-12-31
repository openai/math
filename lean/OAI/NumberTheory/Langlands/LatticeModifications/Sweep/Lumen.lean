module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Sonar
import OAI.NumberTheory.Langlands.Euler.Grid
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Reading a pinion by charge interpolation
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe Euler

namespace Lumen

private def shine (n : ℕ) : ℍ :=
  ⟨⟨n,1⟩, one_pos⟩

private def bulb (d : ℕ) : ∀ i, Fin (one d i + 1) → ℂ :=
  fun _ n => -(shine n : ℂ)

private lemma bulb_inj (d : ℕ) (i) : Function.Injective (bulb d i) := by
  intro n m h
  have hr := congrArg Complex.re (neg_injective h)
  exact Fin.ext (Nat.cast_injective (R := ℝ) hr)

private def lens (d : ℕ) (x : ℚ) : (BoxPt (one d) → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap ((MvPolynomial.aeval (pt (x : ℂ))).toLinearMap.comp
    (Euler.interp (one d) (bulb d)))



variable [PricingAPI] {d : ℕ} {Y : Dial} {s : Sonar d Y}

private lemma through (h : s.TruePrice) (v) (x : ℚ) :
    s.base.P.Z ((tap d s.C x).obj (s.see.obj v)) =
      lens d x (fun j => (Y.price (shine (j ()))).Z v) := by
  obtain ⟨p,deg,real,im⟩ := (Probe.model (one d) ⟨s.base.P, s.base.full⟩).charge (s.see.obj v)
  refine (real (pt x)).trans ?_
  have u : interp _ (bulb d) (fun j => (Y.price (shine (j ()))).Z v) = p := by
    refine Eq.trans ?_ (interp_eval (bulb_inj d) (mem_subbox.mpr deg))
    congr 1
    funext j
    rw [← (h _).charge v]
    exact im _ (here_mem _)
  change _ = MvPolynomial.aeval _ (interp _ _ _)
  rw [u, MvPolynomial.aeval_eq_eval]
  rfl


variable [FundingAPI]

theorem measure (d : ℕ) (z : ℍ) (minTest : ℝ) (cost : ℍ → ℝ) (toll : ℚ → ℝ) :
    ∃ tests : Finset ℚ, (∀ x ∈ tests, minTest ≤ (x:ℝ)) ∧
      ∃ K > 0, ∀ {Y : Dial} {s : Sonar d Y}, s.TruePrice →
        ∀ {w : Y.C.Obj} {δ : ℝ}, 0 ≤ δ →
        (∀ u : ℍ, 1 ≤ u.im → ‖(Y.price u).Z w‖ ≤ cost u * δ) →
        (∀ x ∈ tests,
          s.base.P.mass ((tap d s.C x).obj (s.see.obj w)) -
            ‖s.base.P.Z ((tap d s.C x).obj (s.see.obj w))‖ ≤ toll x * δ) →
        (Y.price z).mass w ≤ K * δ := by
  let hi := pt (minTest+1)
  let raw := (gauge (one d)).tests (here z) hi 1 1
  let tests : Finset ℚ := (raw.image (· ())).filter (fun x : ℚ => minTest ≤ (x:ℝ))
  obtain ⟨C,hC⟩ := (Set.finite_range (fun j : BoxPt (one d) => cost (shine (j ())))).bddAbove
  obtain ⟨L,hL⟩ := ((tests.finite_toSet).image
    (fun x => toll x + ‖lens d x‖ * |C|)).bddAbove
  let recov := (gauge (one d)).recover (here z) hi 1 1
  have pos : 0 < recov := (gauge _).recover_pos ..
  refine ⟨tests, fun x hx => (Finset.mem_filter.mp hx).2,
    recov * (|L|+1),by positivity,?_⟩
  intro Y s h w δ hn ch gap
  have bound : ‖(fun j : BoxPt (one d) => (Y.price (shine (j ()))).Z w)‖ ≤ |C| * δ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun j => (ch _ le_rfl).trans
      (mul_le_mul_of_nonneg_right ((hC (Set.mem_range_self j)).trans (le_abs_self C)) hn)
  rw [← (h z).mass w, mul_assoc]
  have f := Probe.funded (one d) ⟨s.base.P,s.base.full⟩ (here_mem z)
  refine f.recover hi one_pos one_pos _ (by positivity) ?_
  intro j hj
  have hx : j () ∈ tests := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hj, ?_⟩
    have a := (abs_lt.mp (f.near hi one_pos one_pos _ hj ())).1
    dsimp [hi,pt] at a
    linarith
  refine (sub_le_iff_le_add.mp (gap _ hx)).trans ?_
  rw [through h]
  refine (add_le_add le_rfl (((lens _ _).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left bound (norm_nonneg _)))).trans ?_
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right ((hL ⟨_,hx,rfl⟩).trans (by linarith [le_abs_self L])) hn

end Lumen
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
