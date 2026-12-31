module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.MicLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Journey
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-! # Pay prices in journey judgments -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
open _root_.CategoryTheory DG Emission Supply PIT Antennas

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T} {U : UFrame I} {V : UFrame J}
variable {F : Face} {m : S.Records} {n : T.Records}
variable {P : Type} {R : Theme P} {z : Years K R} {W : UFrame P} {o : R.Records}
variable {f : house x U F m ⟶ house y V F n}

theorem stop_reach : Reach (𝟙 (house x U F m)) :=
  fun _ _ => DMap.Shows.refl _

theorem through_reach {g : house y V F n ⟶ house z W F o}
    (p : Reach f) (q : Reach g) : Reach (f ≫ g) := by
  intro z hz
  simpa only [one_mul] using (p hz).trans (q hz)

theorem inv_reach [IsIso f] (p : Reach f) : Reach (inv f) := by
  intro z hz
  simpa only [inv_one] using (p hz).inv

theorem pays [MicLaw] {g : house z W F o ⟶ house y V F n} {p s}
    (h : y.Grown V p s F n) (a : Reach f) (b : Reach g) :
    Prices f g := by
  obtain ⟨r,hr⟩ := Scene.tube_nonempty F.cone
  exact ⟨r,hr,r,hr,_,(MicLaw.current h).powered.complete hr,
    DMap.shows_one.mp (a hr),(DMap.shows_one.mp (b hr)).mapBounded⟩

variable {G : Face} {h : Perch x U F G m} {h' : Perch y V F G n}
variable {u : h.X ⟶ h'.X}

theorem arch (p : Reach u) : Arches u where
  bounds :=
    let ⟨r,hr⟩ := Scene.tube_nonempty F.cone
    ⟨r,hr,r,hr,(DMap.shows_one.mp (p hr)).mapBounded⟩

theorem arch_back [IsIso u] (p : Reach u) : Arches.ReturnTrip u :=
  ⟨inv u,arch (inv_reach p),⟨(DMap.hComp ..).symm ≪≫
    eqToIso (congrArg DMap.h (IsIso.hom_inv_id _)) ≪≫ DMap.hId _⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
