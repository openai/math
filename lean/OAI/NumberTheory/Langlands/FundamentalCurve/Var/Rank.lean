module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Rule.Structural
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.BlueprintCore
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Sb.BoxPlusRank

/-!
# Weight: rank over section total

Template rank is normalized by the size of the state. This normalization
absorbs any disjoint positive-rank system.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open Ranked
variable {N : Ac.{0}} [Abel N] [Measured N]
variable {X Y E F : N}

theorem rk_sort (f : Mor X Y) (U V) :
    rk (low f U V) + rk (high f U V) = rk U + rk V := by
  have h := f.gap_gc U V
  rw [gap_eq, gap] at h
  unfold low high
  linarith

theorem rk_drop (f : Mor X Y) (U) :
    rk U = rk (f.push U) + rk (U ⊓ f.pull ⊥) := by
  have h := rk_sort f U ⊥
  rw [Sb.rk_bot, low, high, sup_bot_eq] at h
  linarith

theorem rk_iso (e : IsoA X Y) (U) : rk (e.hom.push U) = rk U :=
  (len N).sb_push_monic e.hom_monic _

variable [Tensor N]
variable {P : Palette N} {m n d : Machine P}

namespace Scene

variable (S : Scene P)

theorem total_nonneg (m : Machine P) : 0 ≤ S.total m := by
  simpa [total, Sb.rk_bot] using (rk_mono (bot_le (a := S.rel m)))

theorem rk_link (m : Machine P) (c : Loom P m.A) :
    rk (S.link m c) = S.total (m.take c) :=
  rk_iso (m.onTake c).symm _

variable {S}

theorem total_iso (hs : S.Sound) (u : m.Iso n) : S.total n = S.total m := by
  unfold total
  rw [← hs.iso u, rk_iso]

theorem total_pair [TensorMeasured N] (hs : S.Sound) (m n : Machine P) :
    S.total (m.pair n) = S.total m * S.total n := by
  unfold total
  rw [← hs.pair, rk_iso, Sb.rk_tensor]

end Scene

namespace Rule

variable (S : Scene P)

def weight (T : Rule m E) (i : m.Emb n) : ℝ :=
  rk (T n i) / S.total n

theorem weight_sort (T : Rule m E) (U : Rule m F) (f : Mor E F) (i : m.Emb n) :
    weight S (sortLo f T U) i + weight S (sortHi f T U) i =
    weight S T i + weight S U i := by
  unfold weight sortLo sortHi
  rw [← add_div, rk_sort, add_div]

theorem weight_bot (i : m.Emb n) :
    weight S (⊥ : Rule m E) i = 0 :=
  show rk (⊥ : Sb (n.amb ⊗ₒ E)) / _ = _ by rw [Sb.rk_bot, zero_div]

theorem weight_mono {T U : Rule m E} (h : T ≤ U) (i : m.Emb n) :
    weight S T i ≤ weight S U i :=
  div_le_div_of_nonneg_right (rk_mono (h _ i)) (S.total_nonneg _)

theorem weight_nonneg (T : Rule m E) (i : m.Emb n) : 0 ≤ weight S T i :=
  le_trans (weight_bot S i).symm.le (weight_mono S bot_le i)

theorem weight_iso (hs : S.Sound) {T : Rule m E} (ht : T.Natural) (i : m.Emb n) (u : n.Iso d) :
    weight S T (i.trans u.emb) = weight S T i := by
  unfold weight
  rw [← ht, Scene.total_iso hs u]
  exact congrArg (· / _) (rk_iso (u.coh.tensor (.refl _)) _)

variable [TensorMeasured N]

theorem weight_amplify (T : Rule m E) (V : Sb F) (i : m.Emb n) :
    weight S (amplify T V) i = weight S T i * rk V := by
  unfold weight amplify wing
  rw [rk_iso, Sb.rk_tensor, div_mul_eq_mul_div]

theorem weight_full (i : m.Emb n) (hn : 0 < S.total n) :
    weight S (full S m E) i = len N E := by
  unfold weight full
  rw [Sb.rk_tensor, Sb.rk_top]
  exact mul_div_cancel_left₀ _ hn.ne'

variable {S}

theorem weight_pair (hs : S.Sound) {T : Rule m E} (ht : Structural S T)
    (i : m.Emb n) (r : Machine P) (hr : 0 < S.total r) :
    weight S T (i.trans (.left _ r)) = weight S T i := by
  unfold weight
  rw [ht.pair, tote, rk_iso, Sb.rk_tensor, Scene.total_pair hs]
  exact mul_div_mul_right _ _ hr.ne'

end Rule
end OAI.NumberTheory.Langlands.FundamentalCurve.Var

