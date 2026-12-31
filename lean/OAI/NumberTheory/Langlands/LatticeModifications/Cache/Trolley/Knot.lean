module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Artist

/-!
# Journey T
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley
open _root_.CategoryTheory Filter DG Emission Cuisine Supply PIT Freight
open scoped Ac
open Stand

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {F : Face} {m : S.Records}
variable {I' : Type} {S' : Theme I'} {x' : Years K S'} {U' : UFrame I'}
  {F' : Face} {m' : S'.Records}
variable {G : Face} {h : Perch x U F G m} {G' : Face} {h' : Perch x' U' F' G' m'}
variable {M : Type}
variable [GeneralizedBooleanAlgebra M] {t : Trolley h M} {t' : Trolley h' M}
variable {Z : DGCat.{0}} {X : h.X ⟶ h'.X}
open Bandstand Drape

variable {q : h.tY.Packet} {q' : h'.tY.Packet}
variable {L : h.X ⟶ Z} {R : h'.X ⟶ Z}

attribute [local irreducible] DGCat.instCategoryObj DGCat.Obj.h

section

variable {d : Duet L R}
variable (a : t.ArtistT d.A) (b : t'.ArtistT d.D)

lemma ArtistT.tie (eq : t.Ω = t'.Ω)
    (v : h.seed) (w : h'.seed) (hq : t.HotY q) (hq' : t'.HotY q')
    (p : Tube.Pulse d.g (t.pierX d.a v q) (t'.pierX d.b w q')) :
    Nonempty (Tie ((t.rawT v q).map L.h) ((t'.rawT w q').map R.h) p
      (a.line v hq) (b.line w hq')) := by
  refine Tour.tie d.A d.D d.bridge (a.played _ _).pays ?_ p
  rw [eq]
  exact (b.played w hq').pays


include a b in
lemma DoseT.lace (eq : t.Ω = t'.Ω)
    (hq : t.HotY q) (hq' : t'.HotY q')
    {k : Perch.Core X} (p : t.DoseT t' d.g k q q') :
    Nonempty (Lace k.bend (((t.TPlane q).post L.h).pre k.map)
      ((t'.TPlane q').post R.h) pointHigh) := by
  let l v := Classical.choice (ArtistT.tie (d := d) a b eq
      (h.node (k.map.obj v)) (h'.node (k.bend.obj v)) hq hq' (p.pulse v))
  refine ⟨{
    ok := fun _ _ => True
    high := fun _ => .of_forall fun _ => trivial
    iso := fun v _ _ => (l v).iso
    visa := fun v _ _ => (l v).visa
    thread := ?_
    wire := fun {v w} e => .of_forall fun _ _ _ =>
      ((l v).recover (l w) (p.wire e)
        (a.wire (v := h.node (k.map.obj v)) (w := h.node (k.map.obj w))
          hq (k.map.map e))
        (b.wire (v := h'.node (k.bend.obj v)) (w := h'.node (k.bend.obj v))
          hq' (k.bend.peg e))
        (b.wire (v := h'.node (k.bend.obj v)) (w := h'.node (k.bend.obj w))
          hq' (k.bend.num e))).2 }⟩
  intro v _ _ _ _ _
  change L.h.map (𝟙 _) ≫ (l v).iso.hom = (l v).iso.hom ≫ R.h.map (𝟙 _)
  rw [L.h.map_id,R.h.map_id,Category.id_comp,Category.comp_id]

end


lemma JourneyT.cross [RoofLaw] [Stable Z] (eq : t.Ω = t'.Ω)
    (m : t.Funded) (n : t'.Funded)
    (arch : Arches X)
    (j : t.JourneyT t' X L R q q')
    (hq : t.HotY q) (hq' : t'.HotY q')
    (prices : Prices L R)
    (safe : t.Safe) (safe' : t'.Safe) :
    (t.rack.T q).Posted (t'.rack.T q') X L R := by
  obtain ⟨p⟩ := j.dose
  have a : t.ArtistT j.duet.A := ⟨m.toBacking,j.high⟩
  have b : t'.ArtistT j.duet.D := ⟨n.toBacking,j.high'⟩
  obtain ⟨_,hz,_,hz',bd⟩ := arch.bounds
  obtain ⟨_,hy,_,hy',_,c,l,r⟩ := prices
  exact m.crossT n.toWoven safe safe' hq hq' j.k hz hz' hy hy' c bd l r j.duet.B.good
    (fun v => .of_forall fun _ => (a.played (h.node v) hq).pays.fat)
    (DoseT.lace (d := j.duet) a b eq hq hq' p)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley
