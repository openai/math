module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Raw
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Surface
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Inspect
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.LooseWidths
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Currency
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Loyalty
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Packet
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.FullTestWidths

/-! # The front desk -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull

open _root_.CategoryTheory Emission PIT Supply
open scoped Ac

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T}

open FullTest

variable {r s d} (h : P.x.Age P.U r s d P.F P.m)
include h

lemma strict [SurfaceLaw] {π} (a : (stock P π).Arsenal s) {j p}
    (g : (roll P π).live j p) :
    Amber P false (stamp P j p.val) := by
  have e := ((SurfaceLaw.holds P h a).glint j p g).2
  exact ⟨e.relax,fun _ => e⟩

lemma legacy [SurfaceLaw] [PaintLaw] {w p} (g : P.bill.roll.live w p) :
    Amber P false (P.bill.plate w p.val) := by
  obtain ⟨j,rfl⟩ : ∃ j, w = P.key j :=
    ⟨w.1,Prod.ext rfl (Subsingleton.elim _ _)⟩
  let q : (stock P free).Packet :=
    ⟨p.val,⟨Broad.ofParcel (P.bill.edict.packet_parcel p),trivial⟩⟩
  exact strict h (PaintLaw.freeArsenal P h) (j := j) (p := q) g

variable {b : Bool} {S S' : RollSheet P}

variable [InspectLaw]

lemma ticket (a : Amber P b S) : Nonempty (Ticket P S) :=
  ⟨⟨InspectLaw.bright P h free a.loose,_,h.aboard.wealth.forms a.loose.nn⟩⟩

lemma foil [FoilLaw] (a : Amber P b S) (a' : Amber P b S')
    (w : S.tag.width = S'.tag.width) {f : MX P.M S.box S'.box} (g : Foil P.U f) :
    ∃ i, Cross P b S S' i ∧ P.bill.reader.map S S' f = i.hom := by
  obtain ⟨u⟩ := ticket h a
  obtain ⟨v⟩ := ticket h a'
  have t := a.loose.twinkle
  rw [w] at t
  have iso := u.convert v f ⟨_,_,_,h⟩
    (FoilLaw.neutral h.aboard t a'.loose.twinkle (g.mono fun _ e => e _))
  exact ⟨asIso _,.step a a' w f g rfl,rfl⟩

lemma loyal {i Q} (c : Cross P b S S' i) (e : Paid P b S.tag.width Q)
    (u : Ticket P S) (v : Ticket P S') :
    Loyal P S S' i Q u v := by
  induction c with
  | step a a' w f g l =>
    obtain ⟨x,y⟩ := e a a' rfl w.symm f g
    exact u.loyal v f ⟨_,_,_,h⟩ l x y
  | symm c ih =>
    rw [← c.ends.2.2] at e
    exact (ih e v u).symm
  | trans c _ ih jh =>
    obtain ⟨t⟩ := ticket h c.ends.2.1
    refine (ih e u t).trans (jh ?_ t v)
    rwa [← c.ends.2.2]

public theorem front [PaintLawL] [PaintLaw] [SurfaceLaw] [FoilLaw] : Desk P s where
  strict := strict h
  legacy := legacy h
  loose a := fun g => .of_loose ((PaintLawL.armed P h a).glint _ _ g)
  ticket := ticket h
  foil := foil h
  loyal := loyal h
  saves c e := fun y => (fun r => (fun f u v => (loyal h c e u v).saves y r f))
  same c e := fun l u v => (loyal h c e u v).same l

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull
