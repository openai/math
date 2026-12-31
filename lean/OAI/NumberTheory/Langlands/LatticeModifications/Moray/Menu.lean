module

public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Salon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.PlumeGala
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle.Bare

/-!
# Bare and Marker salons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Moray

open Filigree Wall Supply KH Filter MGL FieldSetup
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {g : Rise l Unit} {y : ℕ → S.QuakeShape}
  {K : Set S.clock.Color} {t : Terrain l y} {f : Face} {j : ℕ}

namespace Salon

abbrev markerWindow {R : Roster} {S : Shape R} (c : S.Center)
    {E : FieldOver R.toGround} (C : Scene S E) (t : Tag R.p E.K)
    (h : ∀ j, C.tag j = t) (s : c.Pavilion) :=
  c.showplace C t h s (WittVector.map (algebraMap _ _)) 1

variable {c : (g.shape g.base).Center}

abbrev bare [(g.shape g.base).NoAux] (k : c.Chronicle)
    (Y : Set (Root g)) : Salon g where
  flare := k.flare
  W := c.tube (stage g) (Coil.beta p) (fun _ => rfl)
  Y := Y

abbrev marker {z : c.Quill} {s : c.Pavilion} {q : c.Ink}
    (j : c.Jamboree z s q) (Y : Set (Root g)) : Salon g where
  flare := j.flare
  W := markerWindow c (stage g) (Coil.beta p) (fun _ => rfl) s
  Y := Y

end Salon

/-- Each Bare or Marker flare (e.g. from `Parade`) can be adorned.
For Bare, a Radial variant for horizontal construction (P5).
The set of roots can be picked uniformly before the pricing data. -/
structure Menu (g : Rise l Unit) : Prop where
  bare [(g.shape g.base).NoAux] (c : (g.shape g.base).Center) :
    ∃ Y, ∀ (k : c.Chronicle), k.flare.Tour → ∀ {r}, k.market.Ready r →
      (Salon.bare k Y).Stock r
  radial [(g.shape g.base).NoAux] (c : (g.shape g.base).Center)
    (a : Radii (a := g.y ()) c.a) :
    ∃ Y, ∀ (k : c.Chronicle), k.flare.Tour → ∀ {r}, k.market.Ready r →
      (Salon.bare k Y).Stock r ∧ (Salon.bare k Y).L.Radial Y c.a a
  marker (c : (g.shape g.base).Center) (s : c.Pavilion) : s.Proper →
    ∃ Y, ∀ {z q} (j : c.Jamboree z s q), j.flare.Tour →
      ∀ {r}, j.flare.toBrocade.Ready r → (Salon.marker j Y).Stock r

end OAI.NumberTheory.Langlands.LatticeModifications.Moray
