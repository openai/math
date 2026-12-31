module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive.Chart
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil.Spool
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil.Temperature

/-!
# Thermal budget of Sweep readings
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive

open Analysis.Langlands
open ArithmeticGeometry.Langlands.Pack Logic.Langlands.Pulse Real

variable [Scope] [Clock] {a : ∀ [Tick], Pad ℝ} [∀ [Tick], NeZero a.radix]
    (v : Often a.Valid)
include v

lemma hides_price :
    Moderate base (glim ((-temp a)^2 * log (Nat.card (Veil.Word a)))) := by
  have e : glim ((-temp a)^2 * log (Nat.card (Veil.Word a))) = 1 := by
    pulse [v] with g
    rw [neg_sq,Veil.word_log]
    exact Veil.temp_scale g
  rw [e]; exact moderate_one

lemma ask_price :
    Moderate base (glim ((temp a)^2 * log (Nat.card (Veil.Row a)))) := by
  have e : glim ((temp a)^2 * log (Nat.card (Veil.Row a))) = glim (1/(a.layers:ℝ)) := by
    pulse [v] with g
    rw [Veil.row_log]
    exact Veil.row_scale g
  rw [e]
  refine moderate_one.of_le (by pulse; positivity) ?_
  pulse [v] with g
  exact div_le_self zero_le_one (by exact_mod_cast g.layers)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive
