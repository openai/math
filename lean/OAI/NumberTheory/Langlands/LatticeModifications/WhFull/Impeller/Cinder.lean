module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Spark
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Anchor

/-!
# Word pricing at broad widths

`Cinder`: through insertion along a minted word with nonnegative width,
prices agree at marker rate.
`Gleam`: two plates agree in their signed prices.

`SootLaw`: issuance under squeezing; aggregation for `Cinder` and `Gleam`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller

open scoped Ac
open PIT FullTest Supply Filter

variable {I : Type} {M : Machine I} {p : Lamps M}
variable (s : Station I) (x : Qty) (y : Col → ℝ) (m : I → Marker)

structure Fleck (A : I → Tokens) : Prop extends Mark s x A m where
  spare : RoleSpare s.U A
  limit : Tendsto (fun i => (A i).widthR) s.U.f (nhds y)

def Cinder (P : Plate p) : Prop :=
  ∀ A D : I → Tokens,
    let B := fun i => A i ∪ D i
    Fleck s x y m A → Fleck s x y m B → Fits s A m D →
    Allowed s.U s.K s.F D → RoleSpare s.U D →
    Approaches s.U s.F (fun i => (D i).width) 0 →
    ∀ g : Coins M D, (∀ᶠ i in s.U.f, Mint M i (D i) (g i)) →
    ∀ r t, Auth s A r → Auth s B t →
      let L := fun i =>
        ((p i).eye.map (put M i (A i) (D i) (B i) (g i))).push (P.signed i (A i) (r i))
      let R := fun i => P.signed i (B i) (t i)
      Ble s p m L R ∧ Ble s p m R L

def Gleam (P Q : Plate p) : Prop :=
  ∀ A, Fleck s x y m A → ∀ r, Auth s A r →
    let L := fun i => P.signed i (A i) (r i)
    let R := fun i => Q.signed i (A i) (r i)
    Ble s p m L R ∧ Ble s p m R L

class SootLaw : Prop where
  send {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
      {x y m} {P : Plate p} {a b} {f : Tape M a b} :
    Aboard s p → Squeeze s x x P P →
    Spark s x y m a → Spark s x y m b → f.Sends s P P
  earn {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
      {x y m} {P : Plate p} :
    Aboard s p → Squeeze s x x P P →
      Cinder s x y m P
  carry {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
      {x y m} {P : Plate p} {a b} {f : Tape M a b} :
    s.Adjusted → (∀ i, (p i).Full) → Cinder s x y m P →
    Spark s x y m a → Spark s x y m b →
    (∀ᶠ i in s.U.f, GildUp M i (f.val i)) →
    f.Sends s P P ∧ f.Fills s P P
  glow {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
      {x y m} {P Q : Plate p} {a} {r : Receipts M a} :
    s.Adjusted → (∀ i, (p i).Full) → Gleam s x y m P Q →
    Spark s x y m a → Receipts.Valid s.U r →
    Subtle s p (P.claim r) (Q.claim r) ∧ Subtle s p (Q.claim r) (P.claim r)

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller
