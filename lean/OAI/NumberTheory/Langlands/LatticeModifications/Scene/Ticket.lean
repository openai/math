module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Delay
public import OAI.NumberTheory.Langlands.PaymentPayout

/-!
# Tickets

The ticket at an assignment `g` into `V` is the (possibly only indirectly
available) arrow from the scene's sections assigned to it **after** deferral.
This lets us read charges through face comparisons for which there need be
no direct assignment arrow into `V`.

For each assignment, `Sold` says a ticket exists. `Tender` says a ticket exists
and reads a specified charge a specified way. When sold, use `tender` for
the preferred reading; all readings agree under a suitable bound on the
charge.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene
open CategoryTheory Lab

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
  (A : Scene L) (m : Seal.Mode) (V : Venue M) (p : Route ι κ) (g : A.seed.Rep V.C.Obj)

/-- A ticket into `V` along `p`. -/
abbrev Ticket :=
  A.At m (V.defer L p).P.price (g.post (V.delay L p).h)

def SoldAt (r : ℝ) : Prop := ∃ f, A.Ticket m V p g r f

def Sold : Prop := ∃ r, A.SoldAt m V p g r

/-- There is a ticket reading the specified charge this way. -/
def Tender (q : V.C.Obj → ℂ) :=
  A.Payout m (V.defer L p) (g.post (V.delay L p).h) (V.late L p q)

def tender (q : V.C.Obj → ℂ) : (A.sec m).C.Obj → ℂ :=
  A.paid m (V.defer L p) (g.post (V.delay L p).h) (V.late L p q)

variable {A m V p g} {r : ℝ} {q : V.C.Obj → ℂ} {z : (A.sec m).C.Obj → ℂ}

theorem SoldAt.sold (h : A.SoldAt m V p g r) : A.Sold m V p g :=
  ⟨_,h⟩

theorem Tender.sold (h : A.Tender m V p g q z) : A.Sold m V p g :=
  let ⟨_, _, t, _⟩ := h; ⟨_, _, t⟩

theorem Sold.tender (h : A.Sold m V p g) (q) :
    A.Tender m V p g q (A.tender m V p g q) :=
  let ⟨_, _, t⟩ := h; (t.payout _).chosen

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
