module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Rail.Cartage
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Mileage
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Loop.LoopEnter

/-!
# Cartage on stationary campaigns
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Loop


open Supply Lab _root_.CategoryTheory

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Script}
  {I : Type} {U : UFrame I}
  {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  {k : TFun N K} {m : Seal.Mode}
  {y : Year K S} {p : y.Buttons} {s : ℕ → ℕ} {A : S.Request} {c F : Face}
  {i j : (S.theme I).Pad U}

abbrev rail (h : y.Hum k) (m : Seal.Mode) (c : Face) (i : (S.theme I).Pad U) :
    ((bareDepot K m).hub (years y I) c i).Rail N :=
  Years.Hum.pad (fun _ => h) m c i

variable [DriveLaw N] [BareLaw] [Theme.GrowLaw] [Price.InitialAPI]

lemma cartWalk (h : y.Hum k) (m : Seal.Mode)
    [BookLaw] [CurtainLaw N]
    (r : Ringing U y p s A c F)
    (hi : Fits A c F i) (hj : Fits A c F j)
    (t : i.tempo ≤ j.tempo)
    (iso : IsIso ((bareDepot K m).walk (years y I) (patch A I) c F i j)) :
    (rail h m c i).Cartage (rail h m c j) U
      ((bareDepot K m).accel y A c F i) ((bareDepot K m).accel y A c F j)
      ((bareDepot K m).walk (years y I) (patch A I) c F i j) := by
  have := r.ci
  have q := r.once.cruise (fun _ => h) m hi hj t
  exact ⟨r.walk (bareLaw K m) hi hj t,iso,q.ride,q.inv.ride⟩

lemma cartEnter (h : y.Hum k) [U.CI] {g}
    (single : (bareDepot K m).Threshold (years y I) (U := U) ⊤ (buttons p I) s (patch A I) c g F)
    (double : (bareDepot K m).Threshold (years y _) (U := two U) ⊤ (buttons p _) s (patch A _) c g F)
    (hi : Fits A g F i)
    (win : Window U (fun _ => (bareDepot K m).hub (years y I) g i) (orth c) (c.route g))
    (iso : IsIso ((bareDepot K m).enter U (years y I) c g i.data)) :
    (rail h m c i).Cartage (rail h m g i) U
      ((bareDepot K m).accel y A c F i) ((bareDepot K m).accel y A g F i)
      ((bareDepot K m).enter U (years y I) c g i.data) := by
  have d := Years.Hum.drives (x := years y I) (fun _ => h) U m
  have gate := single.gate_fits hi
  exact ⟨enter (bareLaw K m) inferInstance single double hi win,iso,d.gate gate,d.gate_inv gate⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Loop
