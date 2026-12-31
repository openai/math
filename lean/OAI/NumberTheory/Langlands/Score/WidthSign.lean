module

public import OAI.NumberTheory.Langlands.SignFlip
public import OAI.NumberTheory.Langlands.BiproductWidth
public import OAI.NumberTheory.Langlands.IsoA.MapFlag
import OAI.NumberTheory.Langlands.WidthSignCore
import OAI.NumberTheory.Langlands.Score.WidthBounds
import OAI.NumberTheory.Langlands.Score.NormalizedD1

/-!
# Width on a sign
-/

public section

namespace OAI.NumberTheory.Langlands.Score

open bipro

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] [QLinear C]
    {I : Type*} [Finite I] {X : I → C} {F : Score (Sb (bipro X))}

theorem nd1_signFlip (hf : F.L1) (h : I → Bool) :
    F.nd1 ((signFlip X h).score F) = F.width (fun i => if h i then -1 else 1) := by
  classical
  rw [nd1_eq_width {i | ¬ h i} _ hf] <;>
    simp only [proj_signFlip, Set.mem_ofPred_eq, ite_not, implies_true]

theorem width_eq_zero (hf : F.L2) (x : I → ℝ)
    (h : ∀ c, (signFlip X (fun i => decide (x i = c))).score F = F) :
    F.width x = 0 := by
  let b (c : ℝ) i := decide (x i = c)
  let y (c : ℝ) i := if x i = c then c else 0
  have zero (c : ℝ) : F.width (y c) = 0 := by
    let z i := if b c i then (-1:ℝ) else 1
    have hz : F.width z = 0 := by
      rw [← nd1_signFlip hf.l1 (b c)]
      simp [b, h]
    have hy : y c = fun i => ((-c/2) • z) i + c/2 := by
      funext i
      simp [y,z,b]
      split <;> ring
    rw [hy, width_add_const hf, width_smul, hz, mul_zero]
  have aux (s : Finset ℝ) : F.width (∑ c ∈ s, y c) ≤ 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert c s hc ih =>
      rw [Finset.sum_insert hc]
      apply (width_add_le hf _ _).trans
      simpa [zero] using ih
  let := Fintype.ofFinite I
  have hx : ∑ c ∈ Finset.univ.image x, y c = x := by
    funext i
    simp [y, Finset.sum_apply]
  exact le_antisymm (hx ▸ aux _) (width_nonneg hf x)

end OAI.NumberTheory.Langlands.Score
