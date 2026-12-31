module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Run
public import OAI.NumberTheory.Langlands.LatticeModifications.Sprint
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Printing
public import OAI.NumberTheory.Langlands.LatticeModifications.RateSchedule

/-!
# Era invoice conditions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander
open Costume Emission Custodian Supply Filter
open scoped Ac

class PrintedKit : Prop where
  written {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {x : Costume E s} :
    x.Ready → ∀ m, m.Sound → Written m.tray (x.chart m).book (x.gear m)

variable {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {T : Theme I}
  {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {D : Deck U} {q : Fuel} {s : I → Schedule c}

structure Deposited (D : Deck U) (q : Fuel) (s : I → Schedule c) : Prop where
  aligned : ∀ᶠ i in U.f, q.Aligned (s i) (D.tray i)
  prices : ∀ᶠ i in U.f, (D.tray i).Prices (D.epoch.inn i)
    (fun j => q.rates (s j) (D.tray j))

lemma Deposited.of_hues [SprintKit] (pos : 0 < q.d) (v : D.Valid)
    (h : ∀ᶠ i in U.f, Schedule.Hues (D.epoch.inn i) (D.tray i).badges s) :
    Deposited D q s := by
  have r := v.race.and h
  exact ⟨D.epoch.eventually_iff.mpr (r.mono fun _ p => (SprintKit.sprint p.1 pos p.2).2),
    r.mono fun _ p => (SprintKit.sprint p.1 pos p.2).1⟩

lemma card_match {m : T.Records} {A : T.Patch} (fuel : A.Fueled U q s)
    (ok : A.OK D m) :
    ∀ᶠ i in U.f, ∀ t ∈ (D.kit i).tokens, t.IsMark →
      (m.scale i).factor t = (q.rates (s i) (D.tray i)).scale.factor t := by
  classical
  filter_upwards [ok.scale,fuel] with i b e t h mark
  rw [b t h, e]
  exact ite_eq_left mark

lemma card_match_unit {m : T.Records} {A : T.Patch} (fuel : A.Fueled U q s)
    (ok : A.OK D m) :
    ∀ᶠ i in U.f, ∀ k : Marker, k.word ⊆ (D.kit i).tokens →
      (m.scale i).unit k = (q.rates (s i) (D.tray i)).scale.unit k := by
  filter_upwards [card_match fuel ok] with i b k h
  refine Finset.prod_congr rfl fun _ ht => b _ (h ht) ?_
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
  exact ⟨_,_,rfl⟩

namespace Run
variable (a : Run E T) {m : T.Records}

abbrev books (a : Run E T) (m : T.Records) : Books (a.holder m).gears :=
  fun i => ((a.actor i).chart (m i)).book

end Run
end Lander

end OAI.NumberTheory.Langlands.LatticeModifications
