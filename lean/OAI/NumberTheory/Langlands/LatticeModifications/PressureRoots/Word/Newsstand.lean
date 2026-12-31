module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Word.Edition
import OAI.NumberTheory.Langlands.LatticeModifications.CrownVault

/-!
# The measure and bounded heights
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Word
open AG Wall Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  (w : Word l) {D : Diadem w.rise}
  (k : Crown D) {X : D.Rig}
  {I : Type}

def printColor := w.rise.split (fun i => w.pigment i)

abbrev column (hx : k.on X) : Column X :=
  ⟨k.crop X, w.s.sigma w.a, k.price X hx w.printColor⟩

lemma gross (hx : k.on X) :
    w.volume = (w.s.sigma w.a) * (k.crop X).gross (w.column k hx).L := by
  unfold volume
  congr 1
  change _ = (k.crop X).gross (k.price X hx (w.rise.split _))
  rw [k.gross_split]
  exact (Finset.prod_attach ..).symm


lemma gross_sum (hx : k.on X) :
    w.volume = ∑ i, (w.column k hx).mass 0 i := by
  simp only [w.gross k hx, Farm.Crop.gross, Finset.mul_sum, Column.mass_zero]

include k in
lemma bounded (X : D.Rig) (h) :
    ∃ K, ∀ z, ∀ x : w.rise.Sites z, |w.height D X h x| ≤ K := by
  obtain ⟨rows⟩ := (k.epoch.armed.policy.day X).rows
  obtain ⟨c,hc⟩ := rows.bounded_gauges D.stamp.depth h
  obtain ⟨n,hn⟩ := rows.bounded_gauges D.stamp.depth (-h)
  refine ⟨max c n, fun z x => abs_le.mpr ⟨?_,?_⟩⟩
  · rw [neg_le]
    unfold height measure
    rw [← map_neg]
    exact le_max_of_le_right (hn _ (k.epoch.measure_gauge D.stamp.positive _ _ X))
  · exact le_max_of_le_left (hc _ (k.epoch.measure_gauge D.stamp.positive _ _ X))

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Word
