module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fitted
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting
public import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Lamp of an armor view

Ordinary (not extended-window) lamp: depth zero scalar, lengths already normalized.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Armor

open PIT
open scoped Ac

variable (A : Armor) (v : A.View)

@[instance_reducible]
def lamp : Lamp A.B where
  H := (A.socket v).H
  eye := A.eye v
  τ := 0
  factor := 1
  pos := zero_lt_one

theorem lamp_deep (X) : (A.lamp v).deep X = ⊥ := Mor.range_zero ..

theorem lamp_ν (X) : (A.lamp v).ν X = len _ X := by
  change 1 * _ = _
  rw [one_mul, lamp_deep]
  simpa using (len _).sb_add_quot (⊥ : Sb X)

theorem lamp_unit : (A.lamp v).unit = 1 := by
  rw [Lamp.unit, lamp_ν]
  exact ((A.eye v).len_eval _).trans (by rw [A.B.rank_unit, mul_one, A.scale])

theorem lamp_good : (A.lamp v).Good where
  rich := A.rich v
  unit_pos := by rw [lamp_unit]; exact zero_lt_one
  wr X Y := by simp [lamp]
  flat := ⟨.id _, fun X => by rw [AT.id_app, Mor.ker_aid, lamp_deep]⟩

theorem lamp_short {X Y} (f : A.B.Arr X Y) :
    (A.lamp v).short f = (A.eye v).cost f := by
  rw [Bench.Eye.cost, A.scale, div_one]
  change 1 * _ = _
  rw [one_mul, lamp_deep, Length.rk_seq_monic]
  · rfl
  · rw [Mor.monic_iff_ker, Sb.ker_proj]

end OAI.NumberTheory.Langlands.LatticeModifications.Armor
