module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Own

/-! Change of configuration. Here the freight movement is literally identity. -/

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

variable {c : Config x} (H' : (refit h c).Listed p s σ r) (grow : x.Growth U h.A c.A)
  [Stores]

abbrev fitCore : Perch.Core (fitting h c) :=
  shaft _ (SaddleLaw.stretch_linked (fitting_enlarges H.valid H'.valid grow))
    (MicLaw.current H'.valid.gx).quiet

variable (Ω : M) {d : Unit → ℕ} {a}
  (u : CommonDial x U h.A c.A t.fx m d a)
  (white : Gear.White t.fx a)
  {l : Aglet I} {P} (on : Load H Ω l P)

abbrev fitColumn {o o'} :
    Column (x := home H Ω l) (y := home H' Ω l)
      (Beat.gate u.beat o o') (fitCore H H' grow)
      (l.root _) P (l.root _) P where
  pulse v :=
    have reg := regR H u.left white (AF.Exact.id _) o
    have j : (R H).b.Order (u.left.flute o) (l.root _) P v.val :=
      ⟨on.hot,on.moon.root,v.property⟩
    have k := ((j.port true reg).anchor.port (j.anchor true reg)).trim
    ⟨Iso.refl _, Iso.refl _, Carry.refl _,
      Gate.can (loaded v.property k) (loaded ((fitCore H H' grow).bend.obj v).property k)
        (unison.id _), Earn.refl _⟩
  wire e := by
    rw [wait (e := (fitCore H H' grow).bend.peg e) (x := home H' Ω l) rfl]
    exact (Pulse.move_id ..).mpr (Carry.refl _)

include grow on in
theorem fit :
    Nonempty ((car H Ω l).JourneyT (car H' Ω l) (fitting h c) (fitting h c) (𝟙 _) P P) := by
  have e := fitting_enlarges H.valid H'.valid grow
  obtain ⟨_,g⟩ := (DaylightLaw.lighted H Ω).rayX
  obtain ⟨u⟩ := FlatLaw.common e g.ok
  obtain ⟨z,_⟩ := FlatLaw.grow u e (DaylightLaw.sunny g.white)
    (visa_ok h.ex U t.fx m true) (visa_ok (refit h c).ex U t.fx m true)
  exact ⟨shoreT (x := home H Ω l) (y := home H' Ω l) z.duet (regR H _ g.white (AF.Exact.id _) _)
    (regR H' _ g.white (AF.Exact.id _) _) _ (fitColumn H H' grow Ω u g.white on)⟩
