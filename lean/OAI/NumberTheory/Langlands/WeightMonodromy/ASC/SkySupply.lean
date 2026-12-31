module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Cap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.StageBudget
import OAI.NumberTheory.Langlands.GaloisReciprocity.Bar
import OAI.MeasureTheory.Langlands.BoundaryBasic

/-! Sky bound supply via box budgets. -/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity FundamentalCurve Filter

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid]

theorem skyBound_of_budget [HaveMesh] {C : ℝ} (h : StageBudget (⊥ : LieQuotient T.K) C)
    (c : Backdrop T) [Finite c.sky.G] : SkyBound c.sky C where
  regular _ _ := c.regular_slab ..
  col _ _ _ := c.regular_bar (.of_clopen (isClopen_discrete _)) (measurableSet_singleton _) _ _ _
  energy _ b hb := by
    have hy : b.hi - b.lo ≤ 1 := by linarith [hb.short]
    exact (h.slab c hb.age.le hy).trans_eq (mul_assoc ..)

theorem eventually_skyBound [HaveStageBudget] (T : Tower B) [T.Valid] :
    ∀ᶠ C in atTop, ∀ (c : Backdrop T) [Finite c.sky.G], SkyBound c.sky C := by
  obtain ⟨C,h⟩ := stageBudget (⊥ : LieQuotient T.K)
  filter_upwards [eventually_ge_atTop C] with _ hle c hc
  exact skyBound_of_budget (h.mono hle) c

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
