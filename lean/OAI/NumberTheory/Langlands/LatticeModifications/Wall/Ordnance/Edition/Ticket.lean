module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.LamplightTracks
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Chord

/-!
# Bookings to a cell. Travel through a higher cell or a rig.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Lab

namespace Ordnance

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {σ τ : Type} {r s : Reed S}

namespace Edition

variable (E : A.Edition σ)

/-- Booking of a scan at a cell. -/
def ticket (X : A.Cell r.layer) (p : Scan A.D r) : A.Booking (E.q X) where
  atRig Y f := ∃ a : X.Arrow Y.cell, Turns p a ∧ a.transplant.fee = f

variable {X : A.Cell r.layer} {Y : A.Cell s.layer} {U : A.Rig}
  {p : Scan A.D r} {q : Scan A.D s}

lemma ticket_unique [ScanAPI R] (b : A.Body) (hr : r.Valid) :
    (E.ticket X p).Unique := by
  rintro Y f g ⟨a,ha,rfl⟩ ⟨c,hc,rfl⟩
  rw [b.activate_uniq hr ha hc]

lemma ticket_pass (F : A.Edition τ) (g)
    {a : X.Arrow Y} {f : s.Map r} (ha : a.Tracks f) (hf : f.Reads q p) :
    (E.ticket X p).Pass (F.ticket Y q) (E.token F g a) := by
  constructor
  rintro U m ⟨c,hc,rfl⟩
  refine ⟨_,ha.turns hf hc,?_⟩
  rw [Cell.Arrow.transplant_trans]
  rfl

variable [Finite σ] {E}

lemma ticket_reserve (b : A.Body) (v : E.Valid) (x : E.ok X)
    {a : X.Arrow U.cell} (ha : Turns p a) :
    (Chord.refl A σ).Reserved (E.ticket X p) (E.chart.booking U)
      (E.token E LinearMap.id a) where
  subway := .of_refine (P := E.q X) (Q := E.q U.cell) (f := a.transplant)
    ⟨b.ok a, fun w => (v.pull a x w).symm⟩
  pass _ := by
    constructor
    rintro V f ⟨c,rfl⟩
    refine ⟨_,ha.next c,?_⟩
    rw [Cell.Arrow.transplant_trans]
    rfl

lemma walk [PlateauAPI R] [BlinkLaw R] (b : A.Body) (v : E.Valid) (x : E.ok X)
    {a : X.Arrow U.cell} (ha : Turns p a) :
    ∃ (h : E.chart.shelf.Active U)
      (l : (⟨_,v.healthy b x,X.view p⟩ : A.Quote σ).Leg (E.chart.quote U h) Eq LinearMap.id),
      l.map = E.token E LinearMap.id a := by
  have y := v.up x a
  refine ⟨v.active b y,{
    map := _
    base := rfl
    good := (Into.refl _).token_good b v x y a
    lit := (Into.refl _).token_lit a
    run := by rintro c _ hc _ rfl D; exact ha.view hc D
  },rfl⟩

end Edition
end Ordnance

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
