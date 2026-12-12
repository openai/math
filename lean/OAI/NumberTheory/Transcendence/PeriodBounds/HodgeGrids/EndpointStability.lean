module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Box

/-!
# Stability of endpoints

Part of *Arithmetic estimates* G8; moved from FullBand.Coord and Grid.Box.
-/

@[expose] public noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open LimitStates
open scoped Alphabet

variable [Digit] {α : Type} {t : Therm}

namespace FullBand

variable {B : Batch α} {I : Type} [Finite I] {J K : α → Region}
variable [Lens] [B.VanishingBatch]

lemma gain_mono (a : FullBand B t I) (h : J ≤ᶠ[B.U] K) : a.gain J ≤ a.gain K :=
  a.excess_mono (h.mono fun _ k _ => k)

lemma gain_sub_le (a : FullBand B t I) (h : J ≤ᶠ[B.U] K) :
    a.gain K - a.gain J ≤ algebraMap ℝ _ (Nat.card I * t.width) *
      ((B.coordHi K - B.coordLo K) - (B.coordHi J - B.coordLo J)) := by
  refine le_trans (a.excess_sub_le (h.mono fun _ k _ => k)) ?_
  rw [B.mass_all, B.mass_all, map_mul, map_natCast]
  exact le_of_eq (by ring)

lemma gain_le (a : FullBand B t I)
    (lo : B.coordLo K ≤ B.coordLo J) (hi : B.coordHi J ≤ B.coordHi K) :
    a.gain J ≤ a.gain K := by
  refine (a.gain_mono (K := fun i => J i ⊔ K i) (Eventually.of_forall fun i => le_sup_left)).trans ?_
  rw [← sub_nonpos]
  refine le_trans (a.gain_sub_le (Eventually.of_forall fun i => le_sup_right)) ?_
  rw [B.coordHi_sup, B.coordLo_sup, max_eq_right hi, min_eq_right lo, sub_self, mul_zero]

lemma gain_congr (a : FullBand B t I)
    (lo : B.coordLo J = B.coordLo K) (hi : B.coordHi J = B.coordHi K) :
    a.gain J = a.gain K := le_antisymm (a.gain_le lo.ge hi.le) (a.gain_le lo.le hi.ge)

lemma length_onBand_congr (a : FullBand B t I)
    (lo : B.coordLo J = B.coordLo K) (hi : B.coordHi J = B.coordHi K) :
    (a.onBand J).length = (a.onBand K).length := by
  rw [onBand_length, onBand_length, a.gain_congr lo hi, lo, hi]

lemma Resolved.congr {a b : FullBand B t I} (r : a.Resolved b J)
    (lo : B.coordLo J = B.coordLo K) (hi : B.coordHi J = B.coordHi K) :
    a.Resolved b K := by
  rwa [Resolved, ← length_onBand_congr _ lo hi, ← length_onBand_congr _ lo hi]

lemma Resolved.weaken {a b : FullBand B t I} (r : a.Resolved b J) (le : a ≤ b)
    (lo : B.coordLo K ≤ B.coordLo J) (hi : B.coordHi J ≤ B.coordHi K) :
    a.Resolved b K := by
  have m : a.Resolved b (fun i => J i ⊔ K i) :=
    r.enlarge le (Eventually.of_forall fun i => le_sup_left)
  exact m.congr (by rw [B.coordLo_sup, min_eq_right lo]) (by rw [B.coordHi_sup, max_eq_right hi])

end FullBand

end OAI.NumberTheory.Transcendence.PeriodBounds

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Grid

variable {N : ℕ} {i j : ℤ × ℤ}

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags LimitStates
open scoped Alphabet

variable [Digit] {α : Type} {B : Batch α} {K : LogScale B.U} {t : Therm}
variable {P : PairGauge} {speed : ℕ → ℝ} {W : Square B t}

lemma Built.resolved_coord [FullBand.Lens] [B.VanishingBatch] (g : Built P K N speed W)
    (tr : B.Trace K) {J : α → Region}
    (lo : B.coordLo J ≤ -algebraMap ℝ _ (radius N))
    (hi : algebraMap ℝ _ (radius N) ≤ B.coordHi J) :
    (W.node (bottom N)).Resolved (W.node (top N)) J := by
  have box := tr.macro_box (neg_le_self (radius_nonneg N))
  exact (g.resolved box le_rfl le_rfl).weaken
    (g.toCore.between (in_top N)).1
    (by rw [box.coordLo, map_neg]; exact lo)
    (by rw [box.coordHi]; exact hi)

end OAI.NumberTheory.Transcendence.PeriodBounds.Grid
