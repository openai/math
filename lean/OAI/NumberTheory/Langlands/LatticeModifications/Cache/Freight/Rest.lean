module

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteOps

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Kick

/-! Trivial kick (used for resize, inclusion when no override) -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]


variable (U : UFrame I) (L : Lamps M)
variable (s v x : Batch M.N)

abbrev rest (s : Batch M.N) : Tube.Road s s := .atom (.id M s)

theorem kick_rest : kick U L (rest s) v x = aid _ ∧
    kick U L (rest s).symm v x = aid _ := by
  have m : (switchMeter U L v x).edge (.id M s) = 𝟙 _ := by
    simp only [switchMeter, Tape.wr_id, mealMap_id]; rfl
  have w : (rest s).Valid (switchMeter U L v x) := by
    change IsIso ((switchMeter U L v x).edge (.id M s))
    rw [m]
    infer_instance
  have e : (rest s).eval (switchMeter U L v x) w = Iso.refl _ := Iso.ext m
  rw [kick,kick, Tour.fee_eq _ _ w, Tour.fee_eq (rest s).symm _ w]
  exact ⟨congrArg Iso.hom e, congrArg Iso.inv e⟩

