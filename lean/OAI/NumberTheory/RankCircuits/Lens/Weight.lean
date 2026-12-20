module
public import OAI.NumberTheory.RankCircuits.Lens.Stencil

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
set_option synthInstance.maxSize 4096

/-- Weight of a prime. -/
@[internal, trop_unfold] def hitWeight (p : HPrime) : ℝˢ := p.log / p.num

namespace HitWeight

@[internal, trop_unfold] def err (N δ : ℝˢ) : ℝˢ :=
  4*δ^2 + 4*(hsqrt (hsqrt N))⁻¹

variable {x y N δ : ℝˢ}

/-- Geometry of a prime search interval with log-length δ. -/
@[internal, trop_unfold] def Search (N δ x y : ℝˢ) :=
  0 < N ∧ 0 ≤ δ ∧ N/2 ≤ x ∧ y ≤ 2*N ∧ x*δ ≤ y-x ∧ y-x ≤ y*δ

private theorem bracket (s : HFinset hPrimes)
    (h : ∀ p : HPrime, p ∈ s → x ≤ p.num ∧ p.num ≤ y) :
    x * hsumOn s hitWeight ≤ PNT.logTotal s ∧ PNT.logTotal s ≤ y * hsumOn s hitWeight := by
  have e : ∀ p : HPrime, p ∈ s →
      x * hitWeight p ≤ p.log ∧ p.log ≤ y * hitWeight p := by
    intro p hp
    unfold hitWeight
    constructor <;> cash [h p hp,p.log_pos,p.num_pos]
  standardize with e
  simp only [FMeasure.eval_count, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun p hp => (e p hp).1), Finset.sum_le_sum (fun p hp => (e p hp).2)⟩


theorem upper (pnt : PNT.Effective) (inf : 1 ≺ N) (g : Search N δ x y)
    (s : HFinset hPrimes)
    (h : ∀ p : HPrime, p ∈ s → x ≤ p.num ∧ p.num ≤ y) :
    hsumOn s hitWeight ≤ δ + err N δ := by
  have u := pnt.logTotal_le g.1 inf (x:=x-1) (y:=y) (by trop) (by trop) (by trop)
    s (fun p hp => ⟨by cash [h p hp],(h p hp).2⟩)
  have : 1 ≤ N / hsqrt (hsqrt N) := by trop
  unfold Search at g
  unfold err
  cash [(bracket s h).1, (y-x)*δ, (4*x-y)*δ^2]

theorem lower (pnt : PNT.Effective) (inf : 1 ≺ N) (g : Search N δ x y)
    (s : HFinset hPrimes)
    (h : ∀ p : HPrime, p ∈ s → x ≤ p.num ∧ p.num ≤ y)
    (bad : HFinset hPrimes) (few : (HFinset.card bad : ℝˢ) ≼ hsqrt N)
    (all : ∀ p : HPrime, x ≤ p.num → p.num ≤ y → p ∉ bad → p ∈ s) :
    δ - err N δ ≤ hsumOn s hitWeight := by
  have u := pnt.logTotal_ge g.1 inf (x:=x) (y:=y) (by trop) (by trop)
    s bad few (fun p px => all p px.le)
  unfold Search at g
  unfold err
  cash [(bracket s h).2, (y-x)*δ]

end HitWeight
end OAI.NumberTheory.RankCircuits.Square
