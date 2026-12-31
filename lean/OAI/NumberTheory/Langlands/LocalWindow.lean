module

public import OAI.NumberTheory.Langlands.LocalRecipe.Star

/-!
# Passage of window comparison to local limits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalRecipe

open CategoryTheory.Langlands

open Filter MeasureTheory Depths
open scoped Ac Topology

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LocalCore (C i)]
variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
variable (R : LocalRecipe U C)
variable [Serre.Available.{max u v}] [LocalLimitsKit.{u,v}]

structure WindowPass where
  [window : WindowTensor R.plan.cat]
  pref (d : ℝ) (X : R.cat) :
    R.plan.map (X ⋆ₒ win d (winUnit R.cat)) X
      (fun i => winPref (R.depth i d) (X.rep i)) = winPref d X
  comp (d : ℝ) (X Y : R.cat)
      (hx : ∀ᶠ i in U.f, Killed (R.depth i d) (X.rep i))
      (hy : ∀ᶠ i in U.f, Killed (R.depth i d) (Y.rep i)) :
    R.plan.map (X ⊗ₒ Y) (X ⋆ₒ Y)
      (fun i => winComp (R.depth i d) (X.rep i) (Y.rep i)) = winComp d X Y

class _root_.OAI.NumberTheory.Langlands.WindowLimitsKit : Prop where
  ok {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
      [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
      [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
      [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
      [Serre.Available.{max u v}] [LocalLimitsKit.{u,v}]
      (R : LocalRecipe U C) : Nonempty R.WindowPass

variable [WindowLimitsKit.{u,v}]

def pass : R.WindowPass := Classical.choice (WindowLimitsKit.ok R)

instance : WindowTensor R.plan.cat := R.pass.window

theorem map_winPref (d : ℝ) (X : R.cat) :
    R.plan.map (X ⋆ₒ win d (winUnit R.cat)) X
      (fun i => winPref (R.depth i d) (X.rep i)) = winPref d X :=
  R.pass.pref d X

theorem map_winComp (d : ℝ) (X Y : R.cat)
    (hx : ∀ᶠ i in U.f, Killed (R.depth i d) (X.rep i))
    (hy : ∀ᶠ i in U.f, Killed (R.depth i d) (Y.rep i)) :
    R.plan.map (X ⊗ₒ Y) (X ⋆ₒ Y)
      (fun i => winComp (R.depth i d) (X.rep i) (Y.rep i)) = winComp d X Y :=
  R.pass.comp d X Y hx hy

end OAI.NumberTheory.Langlands.LocalRecipe
