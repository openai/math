module

public import OAI.NumberTheory.Langlands.PNT.PNTChebotarev
public import OAI.NumberTheory.Langlands.PNT.Sharp
public import OAI.NumberTheory.Langlands.DiscriminantBound

/-!
Sharp Chebotarev PNT interface (via GRH).
`chebC` is an absolute constant. `chebCost K s` packages its product with
one plus the logarithmic root discriminant of `K` plus number of exclusions.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.PNT
open Real Module

/-- The uniform theorem at the level of individual elements of the Galois group. -/
structure ChebotarevBound (C : ℝ) : Prop where
  theta {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K]
    {s : Finset Nat.Primes} {g : Gal(K/F)} {w : FinPlace F → ℝ}
    (hw : ElementModel s g w)
    (X : ℝ) (hX : 1 ≤ X) :
    ‖(ideals F).theta w X - X * (finrank F K : ℝ)⁻¹‖ ≤
      C * finrank ℚ F *
      (√X * (1 + log X) * (logRD K + (1 + log X)) + s.card * log X)

class SharpChebotarev : Prop extends Chebotarev, DiscBound, SharpPrimeTheorem where
  uniform : ∃ C : ℝ, 1 ≤ C ∧ ChebotarevBound C

open Classical in
/-- Absolute constant of the sharp Chebotarev theorem. -/
def chebC : ℝ :=
  if _ : SharpChebotarev then SharpChebotarev.uniform.choose else 1

lemma one_le_chebC : 1 ≤ chebC := by
  unfold chebC
  split
  · exact SharpChebotarev.uniform.choose_spec.1
  · exact le_rfl

lemma chebC_pos : 0 < chebC := zero_lt_one.trans_le one_le_chebC

lemma chebBound [h : SharpChebotarev] : ChebotarevBound chebC := by
  rw [chebC, dite_eq_left h]
  exact SharpChebotarev.uniform.choose_spec.2

/-- Cost per element in the simplified square-root-log² estimate over the rationals. -/
def chebCost (K : Type) [Field K] [NumberField K] (s : Finset Nat.Primes) : ℝ :=
  chebC * (1 + logRD K + s.card)

lemma chebCost_pos (K : Type) [Field K] [NumberField K] (s : Finset Nat.Primes) :
    0 < chebCost K s := by
  have := chebC_pos
  have := logRD_nonneg K
  unfold chebCost
  positivity

private lemma simplify {X r n : ℝ} (hX : 1 ≤ X) (hr : 0 ≤ r) (hn : 0 ≤ n) :
    √X * (1 + log X) * (r + (1 + log X)) + n * log X ≤
      (1 + r + n) * √X * (1 + log X)^2 := by
  have hl := log_nonneg hX
  have hs : 1 ≤ √X := one_le_sqrt.mpr hX
  calc
    _ ≤ √X * (1 + log X) * (r * (1 + log X) + (1 + log X)) +
        n * (√X * (1 + log X)^2) := by
      gcongr
      · exact le_mul_of_one_le_right hr (by linarith)
      · exact (by nlinarith : log X ≤ (1 + log X)^2).trans
          (le_mul_of_one_le_left (by positivity) hs)
    _ = _ := by ring

theorem ElementModel.sharp [SharpChebotarev]
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K]
    {s : Finset Nat.Primes} {g : Gal(K/F)} {w : FinPlace F → ℝ}
    (hw : ElementModel s g w) :
    Sharp (ideals F) w (finrank F K : ℝ)⁻¹ (chebCost K s * finrank ℚ F) := by
  intro X hX
  apply (chebBound.theta hw X hX).trans
  have := chebC_pos
  refine (mul_le_mul_of_nonneg_left
    (simplify hX (logRD_nonneg K) (Nat.cast_nonneg _)) (by positivity)).trans (le_of_eq ?_)
  unfold chebCost
  ring

theorem SharpChebotarev.law [SharpChebotarev] : ChebotarevLaw .sharp where
  model hw := hw.sharp.law

end OAI.NumberTheory.Langlands.PNT
