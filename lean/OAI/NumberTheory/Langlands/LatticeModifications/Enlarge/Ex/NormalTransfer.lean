module
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex.Payment
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready.SaleLeg
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Writer
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.LatticeModifications.Sale
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
open CategoryTheory DG Lab

variable {ι κ : Type} {L : Lab ι} {M : Lab κ} {G H : Graph}
  {B : Venue.Writer κ} {p : Route ι κ} {k : ℝ}

section

variable {D : Venue L} {P : Venue M} {x : G.Rep D.C.Obj}
  {y : G.Rep P.C.Obj} {q : D.C.Obj → ℂ}

theorem Payment.pre (h : Payment p D P x y B k q) (f : H.Map G) :
    Payment p D P (x.pre f) (y.pre f) B k q := by
  obtain ⟨a,b,r,t,c,⟨i⟩,e⟩ := h
  exact ⟨a,b,r,t,c,⟨Graph.Rep.isoPre i f⟩,e⟩

theorem Payment.receiveIso (h : Payment p D P x y B k q) {y' : G.Rep P.C.Obj}
    (i : y' ≅ y) :
    Payment p D P x y' B k q := by
  obtain ⟨a,b,r,t,c,⟨u⟩,e⟩ := h
  exact ⟨a,b,r,t,c,⟨u ≪≫ Graph.Rep.isoPost i.symm _⟩,e⟩

theorem Payment.isCharge [BookLaw] (h : Payment p D P x y B k q) (v : P.License L p) :
    IsCharge (C := D.C.triCat) q := by
  obtain ⟨_,_,_,_,rfl⟩ := h.ticket
  exact (v.late (h.bound.through h.charge)).isCharge.collect ..

theorem Payment.restrict [BookLaw] {m : Mail D} {x' : G.Rep m.room.C.Obj}
    {q' : m.room.C.Obj → ℂ}
    (h : Payment p m.room P x' y B k q') (v : P.License L p)
    (s : Retains m x x') : Payment p D P x y B k (m.restrict q') := by
  obtain ⟨a,b,r,t,c,⟨i⟩,e⟩ := h
  refine ⟨a,b,1 * r,m.send ≫ t,fun _ hz => (s.shows hz).trans (c hz),
    ⟨x.postIso (m.send.hComp t) ≪≫ Graph.Rep.isoPost s.image.some t.h ≪≫ i⟩,?_⟩
  rw [(v.late (b.through a)).isCharge.collect_comp, e, DMap.collect_one]
  rfl

end

variable {A : Scene L} {X : BP.Gadget A M} {m : Seal.Mode}
  {q : (A.sec m).C.Obj → ℂ}

theorem payment_of_credit (h : BP.Credit m p X (some B) k q) :
    Payment p (A.sec m) X.V (A.gen m) X.g B k q := by
  obtain ⟨w,a,b,⟨r,t,c,e⟩,witness⟩ := h
  obtain rfl : w = wage X.V B := funext witness
  exact ⟨a,b,r,t,c.shows,c.gen,e⟩

variable [BookLaw] [SealLaw] {f : G.Map A.seed}

-- A ticket on the small graph is already a ticket.
private theorem tender {P : Venue M} {y : A.seed.Rep P.C.Obj}
    (h : Payment p (A.sec m) P ((A.gen m).pre f) (y.pre f) B k q)
    (v : P.License L p) (a : A.Ready) (d : A.Dense m f) (g : A.Sold m P p y) :
    A.Tender m P p y (wage P B) q := by
  obtain ⟨r,t,c,i,e⟩ := h.ticket
  obtain ⟨r',t',c'⟩ := g
  have eq : t = t' := d.unique a (v.seats _) ⟨c,i⟩
    ⟨c'.shows,⟨Graph.Rep.isoPre c'.gen.some f⟩⟩
  subst t'
  exact ⟨r,t,⟨c'.gen,c⟩,e⟩

theorem credit_unique (v : BP.Valid m p X)
    (h : BP.Credit m p X (some B) k q) {k' q'} (h' : BP.Credit m p X (some B) k' q') :
    q = q' := by
  obtain ⟨w,a,b,t,witness⟩ := h
  obtain ⟨w',_,_,t',witness'⟩ := h'
  obtain rfl : w = wage X.V B := funext witness
  obtain rfl : w' = wage X.V B := funext witness'
  exact t.unique v.ready v.license (b.through a) t'

variable [Price.InitialAPI]

/-- Restricting a prescription that meets the criterion. -/
theorem credit {F : Mail (A.sec m)}
    (v : BP.Valid m p X) (d : A.Dense m f)
    {x : G.Rep F.room.C.Obj} (r : Retains F ((A.gen m).pre f) x)
    {P : Venue M} {y : G.Rep P.C.Obj} (vp : P.Staffed)
    (j : Receives X.V P (X.g.pre f) y)
    {q'} (h : Payment p F.room P x y B k q') :
    BP.Credit m p X (some B) k (F.restrict q') := by
  obtain ⟨s,J,j,⟨i⟩⟩ := j
  have a := v.ready
  have l := v.license
  have ll : P.License L p := ⟨vp,l.localFinite,l.safe⟩
  have onPrices := Venue.Leg.of_shows l.toStaffed vp j
  have leg : X.V.Leg P L p p J s := fun _ hz => onPrices (l.safe.maps_closed hz)
  refine ⟨J.collect s (wage P B),h.charge.collect ..,h.bound.collect_quotes leg.base,?_,?_⟩
  · apply (a.tender_leg l ll leg (h.bound.through h.charge)).mpr
    exact tender ((h.receiveIso i).restrict ll r) ll a d ((a.sold_leg l ll leg).mp v.sold.sold)
  · have := vp.finite
    intro X₀
    rw [DMap.collect_apply, inv_smul_eq_iff₀ leg.pos.ne']
    simpa only [Venue.promote_id] using onPrices.writer l.toStaffed vp.here B X₀

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
