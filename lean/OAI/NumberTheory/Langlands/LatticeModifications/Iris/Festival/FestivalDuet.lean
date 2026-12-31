module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Festival
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Node
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.ReadAlong

/-!
# Filaments of a festival
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Custodian PIT Supply Peak Filter
open scoped Topology Ac

variable {I : Type} {M : Machine I} {L : Lamps M}
  {h : Holders L} {s : Station I} {A : Atlas s h}
  {Z C : Type}

namespace Festival

variable {w : Festival A Z C} {q : Call I} {F : Filament I} {r : ℚ}

namespace RootOK

lemma cat (f : w.RootOK q F r) :
    ∀ᶠ i in s.U.f, CatWords (F.a i) ((w.V q).a i) ((w.R q F).a i) :=
  f.fresh.mono fun _ hi => ⟨hi,rfl⟩

end RootOK

namespace CallOK

variable (k : w.CallOK q)
include k

lemma plus : (w.V q).Red (s.onSlots w.S) :=
  k.toValid.delta_amber

lemma satellite : (w.Y q).Red (s.onSlots w.T) :=
  k.full_amber

lemma trial : Duet s w.S w.T (w.V q) (w.early q) q.v :=
  ⟨k.plus,k.early_amber,rfl,rfl,k.early.valid.mono fun _ => And.left,k.early.gate⟩

variable (f : w.RootOK q F r)
include f

lemma fits : Fits (s.onSlots w.S) F.a F.m (w.V q).a :=
  ⟨f.fresh, f.marker ▸ k.toValid.delta_lag⟩

lemma passed : (w.R q F).Red (s.onSlots w.S) := by
  change Amber _ (F.x + w.u) _ F.m
  rw [← f.marker]
  exact k.toValid.wide_amber (by rw [f.marker]; exact f.red) f.fresh

lemma pair : Duet s w.S w.T (w.R q F) (w.Y q) q.m :=
  ⟨k.passed f,k.satellite,f.marker,rfl,
    k.finalMark.valid.mono fun _ => And.left,k.finalMark.gate⟩

end CallOK
end Festival
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
