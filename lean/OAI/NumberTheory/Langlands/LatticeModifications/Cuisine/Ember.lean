module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Flight.Valid.Arm
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wet
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Boiler

/-! Wet endorsement arms a launch. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open Supply PIT Emission

variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {T : Theme I} {x : Years K T} {p}
variable {τ : XP.Torches x p} {k : ℚ} {U : UFrame I} {F : Face} {m : T.Records}
variable {n : ℕ} {φ : Flight (x.machine m) n}

lemma wet_ok {u b}
    (h : (wet (m.station U F) (τ.office F k m) k).admits u b φ)
    (box) :
    (φ.launch u b).OK (τ.decree U F k m) (openLane I) box :=
  Flight.Valid.launch_ok (o := τ.office F k m) h.1 rfl (fun _ _ => Or.inr)
    h.2 h.1.setup.usage.roles box

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
