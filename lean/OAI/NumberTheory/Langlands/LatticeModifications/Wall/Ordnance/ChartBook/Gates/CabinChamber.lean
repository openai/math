module

public import OAI.NumberTheory.Langlands.LatticeModifications.CabinMeter
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Perch

import OAI.NumberTheory.Langlands.LatticeModifications.Film.Boxes

/-!
# Chamber refinancing

One chart book; on one pose. The arithmetic certification goes at
all the active rigs, including rigs used in tandem through earlier
price readings. Here we apply it to recover readings at an original
paying object in a chamber, going even to higher paying rigs.

The Perch ensures the measurements via price refinement have
the same answer at every sufficiently-high meter of our family.
In fact every menu reading at *any* of these meters has this answer,
provided the reading can be carried out there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook

open Lab PIT Emission Supply Teller _root_.Filter Film

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {F : Face} {I : Type} {K : Ac.{0}} [Tensor K]
  {T : Theme I} {x : Years K T} {p : x.Wide} {m : T.Records} {U : UFrame I}
  {b : x.Buttons} {j : ℕ → ℕ}

abbrev Gates (B : A.ChartBook F) (U : UFrame I) (p : x.Wide) (m : T.Records) :=
  (X : A.Rig) → Deposit (m.station U F) (x.wide p m) (B.q X)

namespace Gates

variable {B : A.ChartBook F}

structure Linked (G : B.Gates U p m) (b : x.Buttons) (j : ℕ → ℕ) : Prop where
  at_gate {X} : B.shelf.Active X → (G X).Airport b j
  lift {X Y} {a : B.shelf.Active X} {d : B.shelf.Active Y} (i : B.Rung a d) :
    (G X).LiftOff (G Y) i.leg.map 1

variable [Serre.Available.{0}]

/-- Where the readings take place. One earlier paying seal, one
derivative request (arbitrary). -/
structure CabinRequest (G : B.Gates U p m) (X : A.Rig) where
  active : B.shelf.Active X
  w : Plank (B.q X).ι
  runway : (B.q X).Runway w
  horizontal : (B.q X).dir.old.Safe (orthant F) w.cone
  c : Seal.Mode
  obj : (((G X).concourse w).sec c).C.Obj
  point : (B.q X).ι → ℂ
  derivatives : List ((B.q X).ι → ℝ)

variable {G : B.Gates U p m} {X Y : A.Rig}

/-- Family of meters. Any leg taken with its ticket credential (see
also `journey`: always), any coin. -/
def CabinRequest.family (s : CabinRequest G X) (j : ℕ → ℕ) : Set B.Spot :=
  {t | ∃ (i : B.Rung s.active t.active) (y : (G t.rig).berth.Coin)
     (a : (G X).Airway (G t.rig) i.leg.map),
    t.meter.eval = fun q => runeAt s.point s.derivatives (a.reading y j s.w s.c s.obj q)}

namespace Linked

variable [Deposit.TowerLaw] [Berth.HangarLaw]
  (h : G.Linked b j)

include h

theorem journey {a : B.shelf.Active X} {d : B.shelf.Active Y} (i : B.Rung a d) :
    (G X).Itinerary (G Y) b j i.leg.map 1 :=
  (h.lift i).itinerary (h.at_gate a) (h.at_gate d)

variable [BookLaw] [SealLaw] (s : CabinRequest G X)

abbrev at_rig {d : B.shelf.Active Y} (i : B.Rung s.active d) (y : (G Y).berth.Coin) :=
  (h.journey i).meter s.runway y rfl s.horizontal s.c s.obj s.point s.derivatives

theorem in_family {d : B.shelf.Active Y} (i : B.Rung s.active d) (y : (G Y).berth.Coin) :
    (⟨Y,d,h.at_rig s i y⟩ : B.Spot) ∈ s.family j :=
  ⟨i,y,(h.journey i).airway,rfl⟩

theorem perch [MintLaw] [ScanAPI R] [Price.InitialAPI] (a : A.Body) (g : B.Scaffold) :
    Perch (s.family j) where
  frequent := by
    have := g.ample
    intro n
    obtain ⟨Y,q,d,⟨i⟩⟩ := ((in_season _ |>.mp n).and (g.reaches s.active)).exists
    exact q d _ (h.in_family s i (h.at_gate d).cash)
  climbs := by
    rintro r t ⟨i,y,o,oy⟩ ⟨j,z,p,pz⟩ k hk v hv
    let u : B.Rung r.active t.active := ⟨k,hk⟩
    have ν := h.journey i
    rw [oy,pz]
    exact congrArg _ (ν.continues_on s.runway y (h.at_gate t.active) (h.lift u)
      (.inl ⟨rfl,rfl⟩) z (h.journey u).airway s.c p (j.unique_map a (i.join u))
      s.obj (ν.whole rfl s.horizontal hv))

variable [TillLaw] [Collapse.RateTheorem]

theorem cap {z r M a} (d : PriceBox (B.q X) z s.point s.derivatives r M a)
    (hz : z ∈ s.w.cone.ctube) (t : RateTag) {pt} (hp : pt ∈ s.family j) :
    pt.meter.Cap t r (rateCap t s.derivatives.length (F.light j) r M a *
      ((((G X).concourse s.w).sec s.c).P.fare z s.obj).m) := by
  obtain ⟨i,y,o,k⟩ := hp
  unfold Meter.Cap
  rw [k]
  exact (h.journey i).cap s.runway y s.c rfl s.horizontal d hz s.obj t

/-- Every such roost carries all the readings with the requested caps,
even before choosing an order. -/
theorem closing {v} (hv : Roosts (s.family j) v) (k) : Closing k v where
  high := hv.high
  bounded t _ r _ := by
    let z := s.w.cone.base
    have in_reach : ({z} : Set _) ⊆ (B.q X).dir.cone.tube :=
      Set.singleton_subset_iff.mpr
        (s.runway.tube (h.at_gate s.active).fits.healthy s.w.cone.base_mem)
    obtain ⟨_,_,_,_,d⟩ := compact_box ((B.q X).dir.old.vec 1) r isCompact_singleton in_reach
      (isCompact_singleton (x := s.point + z)) s.derivatives.finite_toSet.isCompact
    have q pt := h.cap s (pt := pt) (box_iff.mpr (d z rfl s.point rfl s.derivatives fun _ h => h))
      (s.w.cone.tube_subset_ctube s.w.cone.base_mem) t
    exact ⟨_,hv.here.mono fun _ hp => q _ hp⟩

end Linked

end Gates

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook
