module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.ContactBand

/-!
# Stocks and velocities
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Real
variable {Leg : Type}

namespace ClockData
variable {c : ClockData Leg} {t : c.Color}

lemma reach_lt_room {i}
    (h : 0 < c.slack t (c.onset i)) :
    c.reach t (c.speed t) i < c.room t i := by
  refine lt_trans ?_ (probes h).2
  calc
    _ < (c.probe t i * exp (-c.extraTime t i true)) * exp _ :=
      mul_lt_mul_of_pos_right (probes h).1 (exp_pos _)
    _ = _ := by rw [mul_assoc, ← exp_add]; ring_nf

variable {a : PanelData} {n : ℕ}

lemma Strict.spans_speed {t : (a.clock n Leg).Color} {l} {p : ℕ}
    (h : (a.clock n Leg).Strict l t) (hp : 0 < p)
    (hs : (a.clock n Leg).Spread (log p) t) :
    (a.clock n Leg).Spans p l t ((a.clock n Leg).speed t) where
  native := h.speed_native_of_spread hp hs
  pairwise := h.pairwise.imp fun e =>
    (reach_lt_room (h.basic.onset_slack_pos _)).trans e.room_lt
  ratio _ _ := (reach_lt_room (h.basic.onset_slack_pos _)).trans
    (hs.room_lt (Nat.cast_pos.mpr hp) ..)

end ClockData

namespace Arrangement
variable {n : ℕ} {E : Type} {A : Arrangement n E Leg} {p : ℕ}
  {t : A.clock.Color} {w : A.clock.Panel → ℝ}

lemma reaches_prev (h : A.clock.Spans p A.order t w)
    (i : A.profile.Leg) :
    A.clock.reach t w (.inl (A.legEquiv i)) <
      A.boxSpeed p w (.inl i.castSucc) := by
  unfold boxSpeed
  generalize e : i.castSucc = k
  cases k using Fin.cases with
  | zero =>
    rcases A.profile.boxWeight_frame _ (w ∘ A.panelEquiv) with ⟨hz, _⟩ | ⟨j, _, he⟩
    · exact ((Nat.ne_of_gt (Fin.pos i)) (congrArg Fin.val hz)).elim
    · rw [he]
      exact h.ratio (A.legEquiv j) _
  | succ j =>
    have lt : j < i := by
      have : i.val = j.val + 1 := congrArg Fin.val e
      rw [← Fin.val_fin_lt, this]
      exact Nat.lt_succ_self _
    exact (A.order_pairwise _).mp h.pairwise j i lt

end Arrangement

end OAI.NumberTheory.Langlands.LatticeModifications
