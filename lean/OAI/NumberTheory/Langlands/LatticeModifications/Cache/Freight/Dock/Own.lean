module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Incline
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Lobby
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Moonbow

/-! Stationary journeys. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission Tube Antennas Gear Stereo
open _root_.CategoryTheory
namespace Dock

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {M : Type} [GeneralizedBooleanAlgebra M]
  {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
  {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {m : S.Records} {h : Perch x U t.fx t.fy m}
  {p : x.Buttons} {r : Recipe U (x.lamp m) M}
  (H : h.Listed p s σ r)

open scoped Stores
open Haven Wharf

variable (Ω : M) {l l' : Aglet I} [Stores]

theorem ownS (u : h.Moon l) (v : h.Moon l') (eq : l.width = l'.width)
    {d : Unit → ℕ} {a} (P : h.tX.Pencil d a) (bright : (car H Ω l).Bright P) :
    Nonempty ((car H Ω l).JourneyS (car H Ω l') (𝟙 _) (𝟙 _) (𝟙 _) P P) := by
  obtain ⟨_,g⟩ := (DaylightLaw.lighted H Ω).rayY
  obtain ⟨j⟩ := (MicLaw.current H.valid.gy).dial g.ok
  have ok := visa_ok h.ey U t.fy m false
  obtain ⟨z,_⟩ := FlatLaw.own j (fun _ _ _ => True) H.valid.gy
    (DaylightLaw.sunny g.white) (fun _ => trivial) ok ok
  have reg : (L H).b.Regular z.duet.a := regL H _ g.white (AF.Exact.id _) _
  obtain ⟨k⟩ := nudgeMoon H (a := z.duet.a)
    (fun _ _ _ g => ⟨g, nofun⟩) reg u v eq
  exact ⟨shoreS (x := home H Ω l) (y := home H Ω l') z.duet u v reg reg
    (fun w => bright.high (h.node w)) (fun w => bright.high (h.node w)) _
    (ownPillar H Ω l l' P (fun _ => unison.id _) k)⟩

theorem ownT {P Q} (u : Load H Ω l P) (v : Load H Ω l' Q)
    (eq : total h l P = total h l' Q) :
    Nonempty ((car H Ω l).JourneyT (car H Ω l') (𝟙 _) (bridge h) (bridge h) P Q) := by
  obtain ⟨_,g⟩ := (DaylightLaw.lighted H Ω).rayX
  obtain ⟨j⟩ := (MicLaw.current H.valid.gz).dial g.ok
  have ok := visa_ok h.ez U t.fx m true
  obtain ⟨r,_⟩ := FlatLaw.own j (fun _ _ _ => True) H.valid.gz
    (DaylightLaw.sunny g.white) (fun _ => trivial) ok ok
  have w := incline H H g.white r
  rw [Category.comp_id] at w
  obtain ⟨z⟩ := w
  have reg : (R H).b.Regular z.duet.a := regR H _ g.white (AF.Exact.id _) _
  obtain ⟨k⟩ := nudgeLoad H Ω u v eq reg
    (tuned_boards (plus h) (upright _ _ _ _ j) true)
  exact ⟨shoreT (x := home H Ω l) (y := home H Ω l') z.duet reg reg _
    (ownColumn H Ω l l' (fun _ => unison.id _) k)⟩
