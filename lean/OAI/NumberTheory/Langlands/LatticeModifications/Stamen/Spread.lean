module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Bulb.Flame
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Extending a flame off the ray

Along a mono of the root that sends gate kernel into gate
kernel and slit into slit, a flame at the large root pulls
back to one at the small root with loss depending on the
relative slit lengths.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open Sweep
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
    {y : N} (p : Bulb y) (T : ActionA C N) {v v' : C}

/-- The bad subobject for transmission through the slit. -/
def loss (J : Sb v) (K : Sb (T v y)) : Sb (T v p.lamp) :=
  (T.right p.lamp).sub J ⊓ (p.arc T v).pull ((T.right p.dress).sub K)

lemma flame_iff (δ : ℝ) (J : Sb v) (K : Sb (T v y)) :
    p.Flame T δ J K ↔
      rk (loss p T J K) ≤ δ * rk ((T.right p.lamp).sub J) := by
  rw [Bulb.Flame, Mor.gap_gc, gap, ← loss]
  constructor <;> intro h <;> linarith

variable {J : Sb v} {J' : Sb v'} {K : Sb (T v y)} {K' : Sb (T v' y)}

omit [Measured C] in
lemma loss_push (e : ∀ a, (T.right a).Exact) {f : Mor v v'}
    (j : f.push J ≤ J') (k : ((T.right y).map f).push K ≤ K') :
    ((T.right p.lamp).map f).push (loss p T J K) ≤ loss p T J' K' := by
  rw [Mor.push_le_iff] at *
  rw [loss, loss, Mor.pull_inf, ← (e _).sub_pull,
    ← Mor.seq_pull, ← p.arc_natural, Mor.seq_pull (p.arc T v),
    ← (e _).sub_pull]
  exact inf_le_inf ((T.right _).sub_mono j) (Mor.pull_mono _ ((T.right _).sub_mono k))

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
