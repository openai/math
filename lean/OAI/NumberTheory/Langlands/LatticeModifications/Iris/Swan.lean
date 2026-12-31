module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Instruments
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Call
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Anchor

/-!
# Switching markers in a tariff

Inputs to the marker-switching lemma.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open PIT Supply Filter

variable {I S T : Type}

def Tariff.Thick {d : Desk I} {X : Cord d} (p : Tariff T X) : Prop :=
  ∀ f, Fair f → ∃ t : ℝ, 0 ≤ t ∧ ∀ᶠ i in d.U.f, X.slice t i ≤ p.pay f i

namespace Swan

variable {M : Machine I} {L : Lamps M} {h : Holders L} {W : ℝ}

structure Ready (s : Station I) (m : I → Marker) (A : I → Tokens) : Prop where
  valid : ∀ᶠ i in s.U.f, (m i).For s.F ∧ (m i).word ⊆ (s.K i).tokens
  gate : ∀ᶠ i in s.U.f, s.Gate (m i)
  spare : RoleSpare s.U (fun i => (m i).word)
  lag : ∀ᶠ i in s.U.f, (s.K i).Before (A i) (m i).word

abbrev edge (s : Station I) (h : Holders L) (W : ℝ) (m : I → Marker) (A : I → Tokens) :=
  word s.U h W (mark m A) (s.unit m)

variable {s : Station I} {A : I → Tokens} {m n : I → Marker} {X : Cord (desk s.U h W)}

def Visible (a : (edge s h W m A).Cut) (P : Plate L) : Prop :=
  let p := fun i => P.cut i (mark m A i)
  let b := fun i => (h i).showCut (a i)
  Ble s L m p b ∧ Ble s L m b p

/-- Engine of the marker-changing argument. One kite provider for
all the fees involved. Satellite fees need to admit protected proxies
on the plate. The other coordinate only needs thickness and a weight. -/
structure Flight (B : Kite.Provider M) (y : Qty)
    (p : Tariff S X) (q : Tariff T (edge s h W m A)) (r : Tariff T (edge s h W n A))
    (safe : (T → ℝ) → Prop) : Prop where
  instruments : Instruments s.U h W
  anchor : Anchor s L B
  payload : Payload s y A
  plain : ∀ᶠ i in s.U.f, (A i).Plain
  left : Ready s m A
  right : Ready s n A
  weighs : ∃ g, X.Weighs g
  thick : p.Thick
  thick_left : q.Thick
  thick_right : r.Thick
  visible (g) : Fair g → (g = 0 ∨ safe g) →
    ∃ P : Plate L, Protected s B y P ∧ Visible (q.pay g) P ∧ Visible (r.pay g) P

class Kit : Prop where
  switches {I S T : Type} {M : Machine I} {L : Lamps M} {h : Holders L} {W : ℝ}
    {s : Station I} {A : I → Tokens} {m n : I → Marker} {X : Cord (desk s.U h W)}
    {B y} {p : Tariff S X} {q : Tariff T (edge s h W m A)} {r : Tariff T (edge s h W n A)}
    {safe} : Flight B y p q r safe → p.Switches q r safe

end Swan

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
