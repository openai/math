module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Pulse
public import Mathlib.Basic.ENNReal.Inv

import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-! Cost through powers of the period. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

namespace Pulse

open scoped ENNReal

variable {C : Ac} [Abel C]
variable (a : AT (AF.id C) (AF.id C)) (v : C → ℝ≥0∞)
variable {X Y : C}

def slice : ℕ → C → ℝ≥0∞
  | 0, _ => 0
  | n+1, X => v X + slice n (a.app X).range.obj

def tip (X : C) : ℝ≥0∞ :=
  ⨆ n, slice a v n X

lemma tip_next (X : C) : tip a v X = v X + tip a v (a.app X).range.obj := by
  unfold tip
  rw [ENNReal.add_iSup]
  apply le_antisymm
  · apply iSup_le
    rintro (_|n)
    · rw [slice]; exact bot_le
    rw [slice]
    exact le_iSup_of_le n le_rfl
  · exact iSup_le fun n => le_iSup_of_le (n+1) (by rw [slice])

lemma tip_ge (X : C) : v X ≤ tip a v X := by
  rw [tip_next]
  exact le_self_add

variable (h : ∀ {X Y : C} {f : Mor X Y}, f.Monic → v X ≤ v Y)

include h

lemma tip_monic {f : Mor X Y} (m : f.Monic) : tip a v X ≤ tip a v Y := by
  apply iSup_mono
  intro n
  induction n generalizing X Y with
  | zero => rw [slice, slice]
  | succ n ih =>
    rw [slice, slice]
    refine add_le_add (h m) ?_
    have e : ((a.app X).range.incl ≫ₐ f).range ≤ (a.app Y).range := by
      rw [Mor.range_seq, Sb.range_incl, ← Mor.range_seq]
      rw [← show f ≫ₐ a.app Y = a.app X ≫ₐ f from a.natural f]
      exact Mor.range_seq_le _ _
    apply ih (f := Sb.lift _ _ e)
    apply Mor.Monic.of_seq (g := (a.app Y).range.incl)
    rw [Sb.lift_incl]
    exact (Sb.incl_monic _).seq m

lemma tip_iso (e : IsoA X Y) : tip a v X = tip a v Y :=
  le_antisymm (tip_monic a v h e.hom_monic) (tip_monic a v h e.inv_monic)

lemma tip_zero (hv : v X = 0) : tip a v X = 0 := by
  apply le_antisymm _ bot_le
  apply iSup_le
  intro n
  induction n generalizing X with
  | zero => rw [slice]; exact le_rfl
  | succ n ih =>
    rw [slice, hv, zero_add]
    exact ih (le_antisymm ((h (Sb.incl_monic _)).trans hv.le) bot_le)

lemma tip_le (z : ∀ X, aid X = 0 → v X = 0)
    {n : ℕ} (hx : Out a n X) : tip a v X ≤ n * v X := by
  induction n generalizing X with
  | zero =>
    have := z X (by simpa [Out] using hx)
    rw [tip_zero a v h this]
    exact bot_le
  | succ n ih =>
    rw [Nat.cast_succ, add_comm _ 1, add_mul, one_mul, tip_next]
    exact add_le_add le_rfl ((ih hx.next).trans (mul_le_mul' le_rfl (h (Sb.incl_monic _))))

end Pulse

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
