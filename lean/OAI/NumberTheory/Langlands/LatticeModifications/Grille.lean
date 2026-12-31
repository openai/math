module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Screen
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Beam.Lodge
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.WidePlate
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.WideFilm.Panel
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Window.Notch
public import OAI.NumberTheory.Langlands.LatticeModifications.BasculeDress

/-!
# Parking at a screened terminal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Emission Rush Lander
open ArithmeticShtukas Mountain

variable {E : Type} [Field E] [NumberField E] {g : FieldSetup E}
variable {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {C : Costumer K} {S : Script}
local notation "D" => bareDepot K Seal.Mode.direct

namespace Lander.Plate

variable (P : Plate l C S) (A : P.wideFilm.reel.Layout)

abbrev dressed := P.wideFilm.dress A

/-- Final parking places: a beam-selected screened region in each terminal. -/
def grille {c : Face} (F : Face) (t : Terrain l y) (W : ℝ) (b : Beam c) (s : ℚ) :
    Set ((P.dressed A).film.terminal D c F t W).C.Obj :=
  (((P.dressed A).reel.years fun _ => W).sifted frame c
    ((P.dressed A).film.pad F t).data (P.win.slits W frame) (c.extend b.ray) s)

end Lander.Plate

/-- Full beam home in a terminal (to be used at narrow width). -/
def Rush.Film.home (q : Film l K S) {c : Face} (F : Face) (t : Terrain l y) (W : ℝ)
    (b : Beam c) (s : ℚ) :
    Set (q.terminal D c F t W).C.Obj :=
  b.home (q.years fun _ => W) frame (q.pad F t).data s

end OAI.NumberTheory.Langlands.LatticeModifications
