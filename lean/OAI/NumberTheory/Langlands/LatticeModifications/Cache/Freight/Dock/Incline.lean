module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Visa
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Haven.Shore
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Stores.Supplies
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Recital.Duet

/-! The incline from Z to X. -/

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

variable {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
  {n : T.Records} {h' : Perch y V t.fx t.fy n}
  {q : y.Buttons} {r' : Recipe V (y.lamp n) M}
  (H' : h'.Listed q s σ r')

variable {d : Unit → ℕ} {a : Lab.Stencil Unit t.fx} {Z : Heart}
variable {α : h.Z ⟶ h'.Z}
variable {u : Pole h.ez U t.fx m d a Z} {v : Pole h'.ez V t.fx n d a Z}
variable {b : Beat u v} {o : Antennas.Permit (x.machine m)}
  {o' : Antennas.Permit (y.machine n)}

open scoped Stores

include H H' in
theorem incline [Stores] (sun : Gear.White t.fx a)
    (w : Recital α (𝟙 _) b o o') :
    Nonempty (Recital (a := (plus h).base u) (b := (plus h').base v)
      (bridge h ≫ α) (bridge h') b o o') := by
  rw [← Category.comp_id (bridge h')]
  exact LowerLaw.lower (plus h) (plus h') (DaylightLaw.sunny sun)
    (MicLaw.current H.valid.gx).powered (MicLaw.current H'.valid.gx).powered
    (MicLaw.current H.valid.gz).powered (MicLaw.current H'.valid.gz).powered
    (plus_linked H.valid) (plus_linked H'.valid) w
