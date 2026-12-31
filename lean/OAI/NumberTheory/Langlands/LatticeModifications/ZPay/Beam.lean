module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Stamp
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.StampCost
import OAI.CategoryTheory.Langlands.FBWin
import OAI.NumberTheory.Langlands.DepthCuts

/-!
# Price after dispatch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ZPay

open CategoryTheory.Langlands

open scoped Ac

open Epic Mirror Depths

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  {g : Gear} {B : g.N} {X : FB C}
  (σ : Stamp g B X) {Y : g.C} {f : Mor (g.c.ev B) Y}

lemma dispatch_gap (ep : f.Epic) {N} (ker : f.ker = σ.sp N)
    {w : ℝ} (hw : w ≤ g.c.W) (s t : Sb (win g.c.W X)) :
    gap (f.push (σ.sp s)) (f.push (σ.sp t) ⊔ D w _) =
      σ.factor * gap ((up X hw).pull (t ⊓ N)) ((up X hw).pull (s ⊓ N)) := by
  rw [← push_D w ep, ← f.push_sup, Mor.gap_gc, Mor.pull_push, ker,
    sup_right_comm, ← σ.sp_ker, ← σ.sp_inf, ← σ.sp_inf, σ.gap_sp,
    ← (up X hw).gap_gc, Mor.push_pull, (exact_up_tau X hw).range, tau_ker]
  congr 1
  unfold gap
  have aux : ((t ⊓ N) ⊓ K w _) ⊓ s ≤ N := inf_le_left.trans (inf_le_left.trans inf_le_right)
  rw [← inf_assoc _ s N, inf_eq_left.mpr aux]

end OAI.NumberTheory.Langlands.LatticeModifications.ZPay
