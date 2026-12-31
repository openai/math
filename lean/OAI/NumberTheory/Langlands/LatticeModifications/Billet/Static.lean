module

public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Pass
public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Reindex
public import OAI.NumberTheory.Langlands.LatticeModifications.Gild.Fare

/-!
## Stock issuance for the infinite lineup

A uniformity in `Reader`: stock can be arranged for the whole lineup,
to work at every ready finite lineup drawn from it.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Billet

open ArithmeticIntersections Arith Supply Wall Filigree Solo Moray
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {W : Palace S} {R : Type}

open Gild

def staticY {p} {l : S.Scope p} (g : Rise l Unit)
    (c : (g.shape g.base).Center) {A : Type} [CommRing A] (s : c.Charts A)
    (f : A →+* l.field.W) (b : c.Masks l.field.W) : Set (Root g) :=
  Classical.epsilon fun Y => Y.Finite ∧ ∀ m t,
    (jewelGem g c s f b t).Cut ((markedLounge g c m s f b).toll t) Y

abbrev Exhibit.stockpile {L : Lineup W R} {m} (e : Exhibit L m) : L.Caches :=
  fun d => staticY (L.g d) (L.center m d) e.s (e.map d) (e.mask d)

structure StaticReader (W : Palace S) (D : Daylight S) (r : Reservoir)
    (c : Census) : Prop where
  issue {R : Type} {L : Lineup W R} {m} (e : Exhibit L m) :
    e.Good → ∀ b : e.Tokens, e.Fundable r b →
    let Y := e.stockpile;
      (∀ d, (e.salon b Y d).Stock r) ∧
      ∀ {α : Type} (u : α → R), (L.reindex u).Ready →
        (e.reindex u).Emerald D r c (fun i => b (u i)) (fun i => Y (u i))

end OAI.NumberTheory.Langlands.LatticeModifications.Billet
