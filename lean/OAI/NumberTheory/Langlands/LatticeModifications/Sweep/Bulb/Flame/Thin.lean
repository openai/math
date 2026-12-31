module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Bulb.Flame
import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Spread
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Pay an inflation to shrink to a comparable subpacket
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Bulb
open scoped Ac

variable {A C : Ac.{0}} [Tensor A] [Abel C] [Measured C]
  {sat : A} (p : Bulb sat) (T : ActionA C A) {x y : C}

variable {p T}

lemma Flame.thin {δ δ' : ℝ} {J : Sb x} {L : Sb y} {K : Sb (T x sat)} {M : Sb (T y sat)}
    (h : p.Flame T δ L M) {f : Mor x y} (m : f.Monic)
    (e : ∀ b, (T.right b).Exact) (j : f.push J ≤ L)
    (k : ((T.right sat).map f).push K ≤ M)
    (bill : δ * rk ((T.right p.lamp).sub L) ≤ δ' * rk ((T.right p.lamp).sub J)) :
    p.Flame T δ' J K := by
  rw [Stamen.flame_iff] at h ⊢
  rw [Sb.rk_eq, ← (len C).sb_push_monic ((e p.lamp).map_monic m)]
  exact (rk_mono (Stamen.loss_push p T e j k)).trans (h.trans bill)

lemma Flame.weaken {δ ε : ℝ} {J : Sb x} {K : Sb (T x sat)}
    (h : p.Flame T δ J K) (l : δ ≤ ε) : p.Flame T ε J K := by
  rw [Stamen.flame_iff] at h ⊢
  exact h.trans (mul_le_mul_of_nonneg_right l ((len C).nonneg _))

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Bulb
