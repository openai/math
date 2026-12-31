module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Grant
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.CarryBack
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Fleet.Group
import OAI.NumberTheory.Langlands.LatticeModifications.BP.Transit
import OAI.NumberTheory.Langlands.LatticeModifications.BP.Tour

/-!
# Grant transfer along a trip
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open _root_.CategoryTheory DG Lab Wall XP _root_.Filter

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
  {A : Ordnance S} {d : Dial S σ}
  {B : Scene (orthant σ)} {M : Lab (Option σ)}
  {m : Seal.Mode} {X : BP.Gadget B M} {T : Tariff} {adm : Tickets A d}

section itinerary
open Wall.Ordnance.ChartBook.Bounty

variable [Price.InitialAPI] [BookLaw] [SealLaw]
  {I : Type} {U : UFrame I} {C : I → Scene (orthant σ)}
  {Y : ∀ i, BP.Gadget (C i) M}
  {f : (B.sec m).C ⟶ (Venue.mix U (fun i => (C i).sec m)).C} {r : ℝ}
  {p : (A.alcove d).Bounty (B.sec m)}
  {q : ∀ i, (A.alcove d).Bounty ((C i).sec m)}

theorem trip_grant (trip : BP.Trip m (railPath σ) X U Y f r)
    (c : Carries p (group U q) f r)
    (h : ∀ᶠ i in U.f, Grant m (q i) (Y i) T adm) :
    Grant m p X T adm where
  valid := trip.valid
  pays := c.pays trip.passport (Fleet.group_pays ⟨trip.crew,h.mono fun _ g => g.pays⟩)
  score s reg u maker r' _ _ fee rep cheap := by
    have a := c (s.valid 1).active (s.valid 1).eligible
    change BP.Score _ _ _ _ _ (p.wage _ _)
    rw [← a]
    exact trip.pull (h.mono fun _ g => g.score s reg u maker r' fee rep cheap)

theorem trip_grant_back (trip : BP.Trip m (railPath σ) X U Y f r)
    (h : ∀ᶠ i in U.f, Grant m (q i) (Y i) T adm) :
    Grant m ((group U q).back f r) X T adm :=
  trip_grant trip (carries_back ..) h

end itinerary

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
