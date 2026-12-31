module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ticket
public import OAI.NumberTheory.Langlands.PaymentCollect

/-!
# Comparing wage issuances

This common shape of comparison compares on any joint quote.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

open _root_.CategoryTheory DG Lab

variable {R : Roster} {S : Shape R}
  {A : Ordnance S} {σ : Type} [Finite σ]

variable {R' : Roster} {S' : Shape R'}
  {B : Ordnance S'} {τ : Type} [Finite τ]
  {b : A.ChartBook σ} {c : B.ChartBook τ}
  {V : Venue (orthant σ)} {W : Venue (orthant τ)}
  {P : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)} {m : Seal.Mode}


/-- Compatibility for a given relation of payments at two venues. -/
def Duet (r : A.Call → B.Call → Prop) (f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ))
    (p : b.Bounty V) (q : c.Bounty W)
    (L : (W.C.Obj → ℂ) → (V.C.Obj → ℂ) → Prop) : Prop :=
  ∀ ⦃d : A.Quote σ⦄ ⦃x y⦄ ⦃hx : b.shelf.Active x⦄ ⦃hy : c.shelf.Active y⦄
    (i : d.Leg (b.quote x hx) Eq LinearMap.id)
    (j : d.Leg (c.quote y hy) r f)
    ⦃s⦄, d.q.dir.Eligible s →
      L (q.wage y (j.hom.script s)) (p.wage x (i.hom.script s))

variable (r : A.Call → B.Call → Prop) (f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ))

/-- Through a horizontal ticket. -/
def Offers (p : b.Bounty (P.sec m)) (q : c.Bounty W) (g : P.seed.Rep W.C.Obj) : Prop :=
  Duet r f p q (P.Tender m W (.ofRat f) g)

/-- Through a single arrow. -/
def Delivers (p : b.Bounty V) (q : c.Bounty W) (F : V.C ⟶ W.C) (u : ℝ) : Prop :=
  Duet r f p q (fun w z => F.collect u w = z)

variable {r f}

/-- A physical compatibility witness also gives one for any strengthening
of the requested leg test (by enlarging the relation on physical calls). -/
theorem Duet.enlarge {p : b.Bounty V} {q : c.Bounty W} {L}
    (h : Duet r f p q L) {r'} (le : ∀ x y, r x y → r' x y) :
    Duet r' f p q L := by
  intro _ _ _ _ _ i j _ hs
  exact h i {j with run := fun s t e => j.run s t (le _ _ e)} hs

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
