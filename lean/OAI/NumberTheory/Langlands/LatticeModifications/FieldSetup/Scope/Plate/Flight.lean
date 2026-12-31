module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Input
public import OAI.NumberTheory.Langlands.Fr.Trace
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape.HorizonRead
import OAI.NumberTheory.Langlands.Plumb
import OAI.NumberTheory.Langlands.LatticeModifications.BridgeClosed

/-!
# Reading on the first flight

Immediately after onset (or anywhere else in this interval), we can see
the modified vertex in the lattice read by the actual trajectory.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate

open Set Fr

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape} {s : Bool} {d : S.Dial}
  (hd : Cursor.Ready (a.arr s) p d)
  {X Y : l.Plate a s}

include hd

lemma flight_main (hh : X.h = Y.h) (hz : X.z = Y.z)
    (i : (a.profile s).Leg)
    {u} (hu : u ∈ Ioc (d.t₁ ((a.arr s).legEquiv i)) (d.t₃ ((a.arr s).legEquiv i))) (r) :
    Mate r ((X.traj d none).M u) ((Y.traj d none).M u) ↔
      (∀ e, Mate r (X.vertex i.castSucc e) (Y.vertex i.castSucc e)) ∧
      (∀ e, Mate r (X.vertex i.succ e) (Y.vertex i.succ e)) := by
  have := haveBridge
  change Mate r (X.mainM d u) (Y.mainM d u) ↔ _
  rw [mainM, mainM, mainRat, mainRat, hh, hz, mate_left, mate_mainAt]
  have hit : (a.slab p s d.color (b := none) (.inl (i, true))).Hit p 0 u := by
    unfold Slab.Hit
    rw [Int.cast_zero, zero_mul, add_zero]
    rwa [← a.main_left (p := p)] at hu
  rw [a.read_main hd hit, Profile.reading]
  simp only [zpow_zero, div_one]
  split
  · exact Iff.rfl
  · exact and_comm

lemma flight_aux (hz : X.z = Y.z) (i)
    {u} (hu : u ∈ Ioc (d.a₁ i) (d.a₂ i)) (r) :
    Mate r ((X.traj d (some i)).M u) ((Y.traj d (some i)).M u) ↔
      Mate r (X.aux i) (Y.aux i) := by
  change Mate r (X.auxM d i u) (Y.auxM d i u) ↔ _
  have hit : (a.slab p s d.color (b := some i) (.inl (0, true))).Hit p 0 u := by
    unfold Slab.Hit
    rw [Int.cast_zero, zero_mul, add_zero]
    exact hu
  rw [auxM, auxM, hz, mate_left, mate_auxAt, a.read_aux hd i hit]
  simp [Profile.active]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate
