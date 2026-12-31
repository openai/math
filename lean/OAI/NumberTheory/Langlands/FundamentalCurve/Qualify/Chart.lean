module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermExactAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.CorrTurn
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Visible

/-!
# Embedding the cover into a local window
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
variable {B : Base} [B.R.NeutralTensor]

/-- Embed along a fixed translate, or along a backward-going path. -/
structure Chart (D : B.R.wires.SubRightAct (TimeGroup G)) (γ : ReturnGerm B.P) where
  path : ℝ → TimeGroup G
  either : (∃ z, path = fun _ => z) ∨ Tendsto (scale ∘ path) atTop (𝓝 0)
  cover : IsCover B D
  good : γ.Good

namespace Chart

variable {D : B.R.wires.SubRightAct (TimeGroup G)} {γ : ReturnGerm B.P}
variable (q : Chart D γ) (b : ℝ)

def atWin (A : B.R.N) (X : NC A) : γ.Cut (B.R.ofN A) b :=
  γ.bar _ b (fun n => turn D A (q.path n) X)

variable [GermExactAPI] {A : B.R.N} {X Y : NC A}

theorem sup (h : Member D A X) (k : Member D A Y) :
    q.atWin b A (X ⊔ Y) = q.atWin b A X ⊔ q.atWin b A Y := by
  simp only [atWin, h.turn_sup k]
  rcases q.either with ⟨z,e⟩|e
  · rw [e]
    exact GermExactAPI.bar_sup q.good _ ((h.move _).visible q.cover) ((k.move _).visible q.cover)
  · exact GermExactAPI.cheap_sup q.good _ A.2 (h.cheap q.cover _ e) (k.cheap q.cover _ e)

theorem inf (h : Member D A X) (k : Member D A Y) :
    q.atWin b A (X ⊓ Y) = q.atWin b A X ⊓ q.atWin b A Y := by
  simp only [atWin, h.turn_inf k]
  rcases q.either with ⟨z,e⟩|e
  · rw [e]
    exact GermExactAPI.bar_inf q.good _ ((h.move _).visible q.cover) ((k.move _).visible q.cover)
  · exact GermExactAPI.cheap_inf q.good _ A.2 (h.cheap q.cover _ e) (k.cheap q.cover _ e)

theorem bot (A) : q.atWin b A ⊥ = ⊥ := by simp only [atWin, turn_bot, q.good.bar_bot]
theorem top (A) : q.atWin b A ⊤ = ⊤ := by simp only [atWin, turn_top, q.good.bar_top]

theorem rank (h : Member D A X) :
    rk (q.atWin b A X) = max b 0 * rk X := by
  simp only [atWin, q.good.rk_bar, h.rk_turn, ReturnGerm.lim_const]

theorem loss (h : Member D A X) (k : Member D A Y) :
    gap (q.atWin b A X) (q.atWin b A Y) = max b 0 * gap X Y := by
  unfold gap
  rw [← q.inf _ h k, q.rank _ h, q.rank _ (h.inf k), mul_sub]

theorem metric (h : Member D A X) (k : Member D A Y) :
    dist (q.atWin b A X) (q.atWin b A Y) = max b 0 * dist X Y := by
  change gap (q.atWin b A X) (q.atWin b A Y) + gap (q.atWin b A Y) (q.atWin b A X) =
    max b 0 * (gap X Y + gap Y X)
  rw [q.loss _ h k, q.loss _ k h, mul_add]

theorem cyl (h : Member D A X) (C) :
    q.atWin b (A ⊗ₒ C) (wl A C X) = γ.left (B.R.ofN A) (B.R.ofN C) b (q.atWin b A X) := by
  simp only [atWin, h.turn_wl, q.good.left_bar]; rfl

theorem lcyl (h : Member D A X) (C) :
    q.atWin b (C ⊗ₒ A) (wr C A X) = γ.right (B.R.ofN C) (B.R.ofN A) b (q.atWin b A X) := by
  simp only [atWin, h.turn_wr, q.good.right_bar]; rfl

theorem rect (h : Member D A X) {C} {Z : NC C} (k : Member D C Z) :
    q.atWin b (A ⊗ₒ C) (tile A C X Z) =
      γ.left (B.R.ofN A) (B.R.ofN C) b (q.atWin b A X) ⊓
        γ.right (B.R.ofN A) (B.R.ofN C) b (q.atWin b C Z) := by
  rw [tile, q.inf _ (h.wl_mem C) (k.wr_mem A), q.cyl _ h, q.lcyl _ k]

end Chart
end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
