module

import OAI.NumberTheory.Langlands.Price.Regular
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Loft
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.BUPReflect
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Independence by diagonal
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe Lab _root_.Filter

variable {C E : DGCat.{0}} [Stable C] [Stable E]
variable [PricingAPI] [ComparisonAPI]

private lemma cost (R : Drum C) (D : Drum E) {f : C ⟶ E}
    (h : f.Shows R.P D.P 1) (d : ℕ) (z : ℍ) (v) :
    (R.sound d z).fare v = (D.sound d z).fare ((pipe d f).obj v) := by
  have g := display_pipe (DMap.shows_one.mp h) d z
  simp [Price.fare,g.mass,g.charge,g.r]

variable [BUP.Law]


private abbrev box (P : Price C.triCat) :=
  BUP.now UFrame.omega (fun _ => C) (fun _ => P)

omit [PricingAPI] [ComparisonAPI] [BUP.Law] in
private lemma reflect (P : Price C.triCat) : (box P).Mirror P :=
  BUP.matches_now .. 

private def topDrum (P : Price C.triCat) : Drum (box P).cat :=
  ⟨(reflect P).fare,(reflect P).complete⟩


variable {P : Price C.triCat}

private lemma box_cost (D : Drum E) {f : C ⟶ E} (h : f.Shows P D.P 1)
    (d : ℕ) (z : ℍ) (v) :
    ((topDrum P).sound d z).fare ((pipe d (box P).diagonal).obj v) =
      (D.sound d z).fare ((pipe d f).obj v) := by
  have m := reflect P
  have n := reflect D.P
  rw [cost (topDrum P) (topDrum D.P) (m.send_shows n tendsto_id (.of_forall fun _ => h)),
      cost D (topDrum D.P) (n.diagonal_shows D.full.regular)]
  rw [← Price.fare_iso _ (objPipeComp ..), m.square n h]
  exact Price.fare_iso _ (objPipeComp ..)

lemma loft_eq (D : Drum E) {f : C ⟶ E} (h : f.Shows P D.P 1)
    (d : ℕ) (z : ℍ) (v) :
    loft P d z v = (D.sound d z).fare ((pipe d f).obj v) := by
  exact Classical.epsilon_spec (p := fun a =>
    ∀ {E : DGCat.{0}} [Stable E] (D : Drum E) (f : C ⟶ E), f.Shows P D.P 1 →
      a = (D.sound d z).fare ((pipe d f).obj v))
    ⟨_, fun D _ g => box_cost D g d z v⟩ D f h


end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
