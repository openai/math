module

public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Menu
import OAI.NumberTheory.Langlands.LatticeModifications.Gild.Fare

/-!
# Requesting a Locker salon
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Locker

open Filigree Wall Supply KH Filter Moray
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {c : (g.shape g.base).Center}

/-- Unmarked treasury at the center, even if there are auxiliary panels. -/
abbrev box (k : c.Chronicle) (Y : Set (Root g)) : Pantry g :=
  ⟨⟨k.market, c.tube (stage g) _ (fun _ => rfl)⟩, Y⟩

/-- The two center options, at a given bare mosaic. -/
inductive Request (c : (g.shape g.base).Center)
| bare (a : (g.shape g.base).NoAux)
| marker (z : c.Quill) (s : c.Pavilion) (q : c.Ink)

def Request.Package : Request c → Type _
| .bare _ => c.Chronicle
| .marker z s q => c.Jamboree z s q

def Request.salon : (o : Request c) → o.Package → Set (Root g) → Salon g
| .bare a => letI := a; Salon.bare
| .marker .. => Salon.marker

abbrev paint {G : Ground} (F : FieldOver G) : WittVector G.p G.k →+* F.W :=
  WittVector.map (algebraMap _ _)

lemma marker_toll {z : c.Quill} {s : c.Pavilion} {q : c.Ink}
    (j : c.Jamboree z s q) (X) (k : c.Chronicle) (Y) (v : S.FanMap) :
    (Salon.marker j X).L.toll v ≤ (box k Y).L.toll v :=
  Gild.marked_toll_le_plain g c s (paint l.field) 1
    j.flare.toBrocade k.market v

lemma Request.toll (o : Request c) (b : o.Package) (X) (k : c.Chronicle) (Y)
    {v w : S.FanMap} (h : v.Sub w) :
    (o.salon b X).L.toll v ≤ (box k Y).L.toll w := by
  apply le_trans _ ((box k Y).L.toll_sub h)
  cases o with
  | bare => exact le_refl ((box k Y).L.toll v)
  | marker z s q => exact marker_toll (z := z) (s := s) (q := q) b X k Y v

end OAI.NumberTheory.Langlands.LatticeModifications.Locker
