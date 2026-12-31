module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullRational
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Track

/-!
# A full marking ticket
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


open _root_.OAI.NumberTheory.Langlands.Witt Shape Profile

variable {R : Roster} (S : Shape R) {A B : R.Alg}

namespace Shape

abbrev fileSlot (x : S.atlas ⊤ A) (i : R.I) :=
  (S.run S.fits_max ≫ S.slot ⊤ i).app x

lemma fileSlot_base (x : S.atlas ⊤ A) (i : R.I) :
    (S.fileSlot x i).base = latSpace.std R.p R.n R.E A :=
  congrArg (fun f : S.atlas ⊤ ⟶ R.bases => (Hom.app f x) i) (S.run_foot S.fits_max)

variable [PerfectRing A R.p] [PerfectRing B R.p] {i : R.I} {x : S.atlas ⊤ A}

lemma fileSlot_clutch (x : S.atlas ⊤ A) (i : R.I) :
    (isoJet.fullGauge ..).app (S.fileSlot x i).clutch = ghostGauge.rat (S.trip x i) := by
  rw [fileSlot, run, Category.assoc, Space.comp_app, bridge_top, slot_track]
  change (isoJet.fullGauge ..).app (isoJet.pt ⊤ _ _) = ghostGauge.pt (Gauge.ghost _)
  rw [← isoJet.ofGauge_pt, isoJet.fullGauge_ofGauge, Gauge.ghost, trip,
    VertexData.map_trip, VertexData.finisher]
  apply congrArg ghostGauge.pt
  congr 1
  · exact congrArg (fun z => VertexData.map z (x i)) (show
      (algebraMap _ (Ghost R.p A)).comp (R.unjet A) =
        (algebraMap (Laurent R.p A) _).comp (R.jetRat A) from
        congrArg (fun z => RingHom.comp z (R.unjet A))
          (IsScalarTower.algebraMap_eq _ (Laurent R.p A) _))
  · exact funext fun _ => Units.ext (Lat.power_one.trans
      (map_natCast (algebraMap (Laurent R.p A) _) _).symm)

abbrev fullStamp (i : R.I) :=
  uBranch R.p R.k R.σ (S.profile i).word ⊤ ⊤

lemma stamp_iff (x : S.atlas ⊤ A) (i : R.I) (g) :
    (∃ d : S.fullStamp i A, (uBranch.atlas ..).app d = S.fileSlot x i ∧
      (uBranch.fullMarker ..).app d = ghostGauge.rat g) ↔
      S.Mark x i g :=
  uBranch.full_rat_iff _ (S.fileSlot_base x i) _ (S.fileSlot_clutch x i) _

namespace Mark

variable {S} {g : R.RatGauge A} (h : S.Mark x i g)

@[no_expose]
def ticket : S.fullStamp i A := ((S.stamp_iff x i g).mpr h).choose

lemma atlas_ticket :
    (uBranch.atlas ..).app h.ticket = S.fileSlot x i :=
  ((S.stamp_iff x i g).mpr h).choose_spec.1

lemma marker_ticket :
    (uBranch.fullMarker ..).app h.ticket = ghostGauge.rat g :=
  ((S.stamp_iff x i g).mpr h).choose_spec.2

lemma map_ticket (φ : A ⟶ B) :
    (S.fullStamp i).map φ h.ticket = (h.map φ).ticket :=
  uBranch.full_ext (by
    rw [Hom.naturality,atlas_ticket,atlas_ticket]; exact (Hom.naturality ..).symm) (by
    rw [Hom.naturality,marker_ticket,marker_ticket]; exact (ghostGauge.rat_map ..).symm)

end Mark

lemma exists_ticket (x : S.atlas ⊤ A) (i : R.I) (d : S.fullStamp i A)
    (hd : (uBranch.atlas ..).app d = S.fileSlot x i) :
    ∃ g, ∃ h : S.Mark x i g, h.ticket = d := by
  obtain ⟨g,e⟩ := uBranch.full_rat d (by rw [hd]; exact S.fileSlot_base ..)
  have h : S.Mark x i g := (S.stamp_iff x i g).mp ⟨_,hd,e.symm⟩
  exact ⟨_, h, uBranch.full_ext (h.atlas_ticket.trans hd.symm) (h.marker_ticket.trans e)⟩

lemma g_of_ticket_eq {g g' : R.RatGauge A} {x' : S.atlas ⊤ A} {h : S.Mark x i g}
    {h' : S.Mark x' i g'} (e : h.ticket = h'.ticket) : g = g' :=
  ghostGauge.rat_injective (by rw [← h.marker_ticket,e,h'.marker_ticket])

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
