module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Test

/-!
# Local row bookkeeping

*p-adic Schanuel* 5626–8 and 5639: cost of assembling blocks;
pivot observation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Test

open Puiseux Arith

/-- Assembling *without* requiring any summability conditions on
the budgets; in fact per embedding.
And full row rank for any evaluation of entries preserving zero and one,
scoring with arbitrary nonzero multipliers. -/
def LocalRow : Prop :=
  ∀ (M Y) (Q C J K : Type)
    [Fintype Q] [Fintype C] [Nonempty C] [Fintype J] [Field K]
    (T : Test M Y Q C J K),
    (∀ (e : J → ℕ+) v (σ : K →+* completedAt v)
        (m : J → ℤ) (b : ℝ) (h : J → ℝ),
      0 ≤ m → 0 ≤ b → 0 ≤ h →
      (∀ i c, c ∉ Set.range T.pivot →
        Pole m (T.block i c) ∧ Guard e m v σ b h (T.block i c)) →
      Pole m (stitch M Y T.block) ∧ Guard e m v σ
        (b + if v = none then Real.log (Fintype.card (Q × C)) else 0)
        h (stitch M Y T.block)) ∧
    ∀ (F : Type) [Field F] (f : Puiseux J K → F) (w : C → F),
      f 0 = 0 → f 1 = 1 → (∀ c, w c ≠ 0) →
      (stitch M Y (fun i c => w c • (T.block i c).map f)).rank =
        Fintype.card (Q × M.port)

end OAI.NumberTheory.Transcendence.VolumeComparison.Test
