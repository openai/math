module

public import OAI.AlgebraicGeometry.Langlands.CFF.Frame
public import OAI.AlgebraicGeometry.Langlands.Berk.CurveDefs
import OAI.AlgebraicGeometry.Langlands.FrameSlope

/-! # Curvature from near-center low values -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open Berk CFF Filter Topology

variable {k F : Type} [Field k] [Field F] [Algebra k F] [CFF.Curve k F] [IsAlgClosed k]
    {K : Type} [NontriviallyNormedField K] [Algebra k K]
    [IsUltrametricDist K] [IsAlgClosed K] [CompleteSpace K]
    {S : Finset (Place k F)} {l : Place k F → ℝ} {b P : ℝ} {p : Place k F → ℝ}

theorem pitch (h : Strict K S l)
    (lt : P < ∑ w ∈ S, (p w - b) / l w) :
    ∃ q : Place k F → ℝ, P ≤ ∑ w ∈ S, q w ∧
      ∃ ε > 0, ∃ r > b,
      ∀ {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
        [CompleteSpace A] [Affinoid K A]
        (Γ : Frame K S A) (u : (A →ₐ[K] K) → ℝ),
        WPSHOn (Γ.star l) (fun y => Γ.slope q (pt y) - u y) →
        (∀ w ∈ S, ∀ z, Γ.leg w (pt z) = l w → p w ≤ u z) →
        ∀ z, (∀ w ∈ S, Γ.leg w (pt z) < ε) → r ≤ u z := by
  have g : Continuous (fun x => ∑ w ∈ S, (p w - x) / l w) := by fun_prop
  obtain ⟨x,gt,gtb⟩ := ((g.continuousWithinAt (s := Set.Ioi b) (x := b) |>.eventually
    (lt_mem_nhds lt)).and self_mem_nhdsWithin).exists
  change _ < ∑ w ∈ S, (p w - x) / l w at gt
  obtain ⟨r,br,rx⟩ := exists_between (show b < x from gtb)
  let q w := (p w - x) / l w
  have small : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ w ∈ S, e ≤ l w ∧ |q w| * e ≤ x - r :=
    (eventually_all_finset S).mpr fun w hw =>
      Eventually.and (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (h w hw).1))
          ((continuous_const.mul continuous_id').continuousWithinAt.eventually
            (ge_mem_nhds (by simpa using rx)))
  obtain ⟨e,he,pos⟩ := (small.and self_mem_nhdsWithin).exists
  refine ⟨q,gt.le,e,pos,r,br,?_⟩
  intro A _ _ _ _ _ Γ u ps bound z near
  have m : Γ.slope q (pt z) - u z ≤ -x := by
    refine Γ.maximum h ps ?_ z (fun w hw => (near w hw).le.trans (he w hw).1)
    intro y hy
    obtain ⟨hw,len⟩ := (Γ.pt_mem_edge h y).mp hy
    rw [Γ.slope_pt,ite_eq_left hw,len]
    unfold q
    rw [div_mul_cancel₀ _ (h _ hw).1.ne']
    linarith [bound _ hw y (by rw [Γ.leg_pt hw,ite_eq_left rfl,len])]
  have sm : -Γ.slope q (pt z) ≤ x - r := by
    rw [Γ.slope_pt]
    split
    · rename_i hw
      rw [← neg_mul, show (Γ.branch z).length = Γ.leg (Γ.branch z).w (pt z) by
        simp [Γ.leg_pt hw]]
      exact (mul_le_mul (neg_le_abs _) (near _ hw).le
        (Γ.leg_nonneg ..) (abs_nonneg _)).trans (he _ hw).2
    · simpa using rx.le
  linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
